module

public import TuranUniversality.Computation.MazoyerAutomaton
public import Mathlib.Tactic.IntervalCases

/-!
# The executable finite Mazoyer trajectory and its exact local semantics

The list update is adapted from Pierre Letouzey's `algo.v` (2001), accompanying
Jean Duprat's proof of Mazoyer's automaton.  Source, commit, original authors
and LGPL-2.1-or-later license are preserved in
`docs/reference/mazoyer-duprat-firing-squad/`.

The finite model uses the fixed exterior colours `L` on the left and `G` on
the right.  Local transition checks uniquely determine its entire trajectory.
The short-width theorems below use kernel reduction (`decide`), not native
evaluation and not an external simulation result.  The universal all-width
apex theorem is a separate geometric statement, not an assumed field here.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color

/-- The fixed right exterior is the default value outside the finite list. -/
def cell (row : List Color) (i : ℕ) : Color := row[i]?.getD G

/-- The accumulator holds the old left neighbour. -/
def nextFrom (left : Color) : List Color → List Color
  | [] => []
  | c :: tail => transition left c (cell tail 0) :: nextFrom c tail

def finiteUpdate (row : List Color) : List Color := nextFrom L row

def finiteInitial (N : ℕ) : List Color := G :: List.replicate N L

def finiteRow (N : ℕ) : ℕ → List Color
  | 0 => finiteInitial N
  | t + 1 => finiteUpdate (finiteRow N t)

@[simp] theorem nextFrom_length (left : Color) (row : List Color) :
    (nextFrom left row).length = row.length := by
  induction row generalizing left with
  | nil => rfl
  | cons c tail ih => simpa [nextFrom] using ih c

@[simp] theorem finiteUpdate_length (row : List Color) :
    (finiteUpdate row).length = row.length := nextFrom_length L row

@[simp] theorem finiteInitial_length (N : ℕ) :
    (finiteInitial N).length = N + 1 := by simp [finiteInitial]

@[simp] theorem finiteRow_length (N t : ℕ) :
    (finiteRow N t).length = N + 1 := by
  induction t with
  | zero => exact finiteInitial_length N
  | succ t ih => simpa [finiteRow] using ih

/-- The old left neighbour, including the specified exterior at index zero. -/
def leftCell (left : Color) (row : List Color) : ℕ → Color
  | 0 => left
  | i + 1 => cell row i

theorem cell_nextFrom (left : Color) (row : List Color) {i : ℕ}
    (hi : i < row.length) :
    cell (nextFrom left row) i =
      transition (leftCell left row i) (cell row i) (cell row (i + 1)) := by
  induction row generalizing left i with
  | nil => simp at hi
  | cons c tail ih =>
    cases i with
    | zero => simp [cell, nextFrom, leftCell]
    | succ i =>
      have hit : i < tail.length := by simpa using hi
      have h := ih c hit
      cases i <;> simpa [cell, nextFrom, leftCell] using h

theorem cell_finiteRow_step (N t i : ℕ) (hi : i ≤ N) :
    cell (finiteRow N (t + 1)) i =
      transition (leftCell L (finiteRow N t) i)
        (cell (finiteRow N t) i) (cell (finiteRow N t) (i + 1)) := by
  apply cell_nextFrom
  simpa using Nat.lt_succ_of_le hi

/-- Exact local transition checks suffice to identify a finite successor row. -/
theorem finiteUpdate_eq_of_local (source target : List Color)
    (hlen : target.length = source.length)
    (hstep : ∀ i, i < source.length →
      cell target i = transition (leftCell L source i) (cell source i)
        (cell source (i + 1))) : target = finiteUpdate source := by
  apply List.ext_getElem (hlen.trans (finiteUpdate_length source).symm)
  intro i hi hj
  have hs : i < source.length := by simpa [hlen] using hi
  have ht := hstep i hs
  have hu := cell_nextFrom L source hs
  have hv : i < (nextFrom L source).length := by simpa using hs
  simpa [cell, finiteUpdate, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hv] using ht.trans hu.symm

/-- Determinism for actual finite rows under the concrete radius-one table. -/
theorem finite_trajectory_unique (N : ℕ) (rows : ℕ → List Color)
    (h0 : rows 0 = finiteInitial N)
    (hlen : ∀ t, (rows t).length = N + 1)
    (hstep : ∀ t i, i ≤ N →
      cell (rows (t + 1)) i = transition (leftCell L (rows t) i)
        (cell (rows t) i) (cell (rows t) (i + 1))) : rows = finiteRow N := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h : rows (t + 1) = finiteUpdate (rows t) := by
      apply finiteUpdate_eq_of_local _ _ ((hlen _).trans (hlen _).symm)
      intro i hi
      exact hstep t i (by rw [hlen] at hi; omega)
    rw [h, ih]
    rfl

theorem finite_fire_persists_one {N t i : ℕ} (hi : i ≤ N)
    (h : cell (finiteRow N t) i = F) : cell (finiteRow N (t + 1)) i = F := by
  rw [cell_finiteRow_step N t i hi, h, transition_fire]

theorem finite_fire_persists {N t s i : ℕ} (hi : i ≤ N) (hts : t ≤ s)
    (h : cell (finiteRow N t) i = F) : cell (finiteRow N s) i = F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  clear hts
  induction d with
  | zero => simpa using h
  | succ d ih => exact finite_fire_persists_one hi ih

theorem finite_no_fire_before_general {N T i : ℕ} (hi : i ≤ N)
    (hG : cell (finiteRow N T) i = G) {t : ℕ} (ht : t ≤ T) :
    cell (finiteRow N t) i ≠ F := by
  intro hF
  have h := finite_fire_persists hi ht hF
  rw [hG] at h
  cases h

/-- The exact first-fire specification on a finite interval. -/
def SynchronizesAt (N T : ℕ) : Prop :=
  (∀ i, i ≤ N → cell (finiteRow N T) i = F) ∧
    ∀ t, t < T → ∀ i, i ≤ N → cell (finiteRow N t) i ≠ F

/-- A row of generals becomes a row of fire, including both boundaries. -/
theorem all_general_fires (N t : ℕ)
    (hG : finiteRow N t = List.replicate (N + 1) G) :
    finiteRow N (t + 1) = List.replicate (N + 1) F := by
  have haux : ∀ n left, (left = L ∨ left = G) →
      nextFrom left (List.replicate n G) = List.replicate n F := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro left hleft
      rcases hleft with rfl | rfl
      all_goals
        have hcell : cell (List.replicate n G) 0 = G := by
          cases n <;> simp [cell]
        simp only [List.replicate_succ, nextFrom, hcell]
        rw [ih G (Or.inr rfl)]
        rfl
  simpa [finiteRow, finiteUpdate, hG] using haux (N + 1) L (Or.inl rfl)

/-- A proved non-firing apex row is enough to prove first-fire synchronization. -/
theorem synchronizes_of_apex {N T : ℕ}
    (hG : finiteRow N T = List.replicate (N + 1) G) : SynchronizesAt N (T + 1) := by
  constructor
  · intro i hi
    rw [all_general_fires N T hG]
    simp [cell, Nat.lt_succ_of_le hi]
  · intro t ht i hi
    apply finite_no_fire_before_general hi (t := t) (T := T)
    · rw [hG]
      simp [cell, Nat.lt_succ_of_le hi]
    · omega

/-- The raw table does not solve the two-cell interval.  This explicit
counterexample is why the upstream width assumption must not be omitted. -/
theorem two_cell_failure :
    cell (finiteRow 1 3) 0 = L ∧ cell (finiteRow 1 3) 1 = F := by decide

/-- Three cells are the first nontrivial short case admitted by the raw table. -/
theorem apex_three : finiteRow 2 3 = List.replicate 3 G := by decide

theorem synchronizes_three : SynchronizesAt 2 4 := synchronizes_of_apex apex_three

theorem apex_four : finiteRow 3 5 = List.replicate 4 G := by decide

theorem synchronizes_four : SynchronizesAt 3 6 := synchronizes_of_apex apex_four

theorem apex_five : finiteRow 4 7 = List.replicate 5 G := by decide

theorem synchronizes_five : SynchronizesAt 4 8 := synchronizes_of_apex apex_five

end TuranUniversality.Computation.Mazoyer
