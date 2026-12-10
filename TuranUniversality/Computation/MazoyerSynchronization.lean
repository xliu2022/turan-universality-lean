module

public import TuranUniversality.Computation.MazoyerApex
public import TuranUniversality.Computation.MazoyerFinite

/-!
# Full first-fire synchronization for the concrete six-state table

The half-line geometric proof translates Jean Duprat's `final.v`; the finite
row readback adapts the boundary comparison in Pierre Letouzey's `algo.v`.
Both are LGPL-2.1-or-later, with exact source, authors, commit and license in
`docs/reference/mazoyer-duprat-firing-squad/`.

The main theorem is unconditional apart from the genuine size restriction:
`2 < N` implies that all `N+1` cells of the actual finite list trajectory
first enter `F` at time `2*N`.  The two exterior colours are `L,G`.
For a wall interval with at least two interior cells this restriction holds.
The first-fire part follows from the proved all-general penultimate row and
the literal absorbing-fire transition entries.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

theorem initial_left_row (N : ℕ) (hN : 0 < N) :
    Horizontal0 0 0 (N - 1) (ColorAt N G) (ColorAt N L) := by
  refine ⟨rfl, ?_⟩
  intro d hd
  exact initial_soldier (by omega) (by omega)

theorem initial_right_row (N : ℕ) :
    Horizontal1 0 (N + 1) (N - 1) (ColorAt N G) (ColorAt N C) (ColorAt N L) := by
  refine ⟨initial_right_general N, initial_right_C N, ?_⟩
  intro d _
  exact initial_exterior (by omega)

theorem right_generals (N : ℕ) (hN : 0 < N) :
    Vertical 1 (N + 1) (2 * N - 1) (ColorAt N G) := by
  have hh := Ht1_VV (initial_right_row N)
  convert hh using 1; omega

theorem right_general (N : ℕ) (hN : 0 < N) {t : ℕ} (ht : t ≤ 2 * N) :
    state N t (N + 1) = G := by
  cases t with
  | zero => exact initial_right_general N
  | succ t =>
    have hh := right_generals N hN t (by omega)
    simpa [ColorAt, Nat.add_comm] using hh

theorem initial_double_diagonal (N : ℕ) (hN : 2 < N) :
    DoubleDiagonal N (N - 2) 0 N := by
  have hh := Ht0_DDf (by omega : 1 < N - 1) (initial_left_row N (by omega))
  convert hh using 1 <;> omega

/-- The exact all-general penultimate row, for every admitted interval size. -/
theorem apex (N : ℕ) (hN : 2 < N) :
    Horizontal (2 * N - 1) 0 N (ColorAt N G) := by
  have hv : Vertical (N - 2 + 1) (0 + N + 1) N (ColorAt N G) := by
    simpa using vertical_subset (t' := N - 2 + 1) (n' := N)
      (by omega) (by omega) (right_generals N (by omega))
  have hh := DD_Hg N N (N - 2) 0 (initial_double_diagonal N hN) hv
  convert hh using 1; omega

/-- Simultaneous fire in the actual half-line model. -/
theorem firing_squad (N : ℕ) (hN : 2 < N) :
    Horizontal (2 * N) 0 N (ColorAt N F) := by
  have hh := Hg_Hf (by omega) (apex N hN)
    (right_general N (by omega) (t := 2 * N - 1) (by omega))
  convert hh using 1; omega

theorem first_fire (N : ℕ) (hN : 2 < N) {t i : ℕ} (ht : t < 2 * N) (hi : i ≤ N) :
    state N t i ≠ F := by
  apply no_fire_before_general (N := N) (T := 2 * N - 1)
  · simpa [ColorAt] using apex N hN i hi
  · omega

theorem finiteInitial_eq_initial (N i : ℕ) (hi : i ≤ N) :
    cell (finiteInitial N) i = initial N i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hiN : i < N := by omega
    have hn₀ : i ≠ N := by omega
    have hn₁ : i ≠ N + 1 := by omega
    simp [finiteInitial, cell, initial, hiN, hn₀, hn₁]

theorem cell_right_exterior (N t : ℕ) : cell (finiteRow N t) (N + 1) = G := by
  simp [cell]

/-- The finite trajectory reads exactly the proved half-line history up to
and including its first fire.  The boundary equality is proved above, not
supplied as a correctness premise. -/
theorem finite_eq_state (N : ℕ) (hN : 0 < N) :
    ∀ t, t ≤ 2 * N → ∀ i, i ≤ N → cell (finiteRow N t) i = state N t i := by
  intro t
  induction t with
  | zero =>
    intro _ i hi
    exact finiteInitial_eq_initial N i hi
  | succ t ih =>
    intro ht i hi
    have hp : t ≤ 2 * N := by omega
    rw [cell_finiteRow_step N t i hi]
    cases i with
    | zero =>
      change transition L (cell (finiteRow N t) 0) (cell (finiteRow N t) 1) = state N (t + 1) 0
      rw [ih hp 0 (by omega), ih hp 1 (by omega), state_boundary]
    | succ i =>
      change transition (cell (finiteRow N t) i) (cell (finiteRow N t) (i + 1))
        (cell (finiteRow N t) (i + 2)) = state N (t + 1) (i + 1)
      rw [ih hp i (by omega), ih hp (i + 1) hi, state_step]
      by_cases hi' : i + 2 ≤ N
      · rw [ih hp (i + 2) hi']
      · have heq : i + 2 = N + 1 := by omega
        rw [heq, cell_right_exterior, right_general N hN hp]

/-- Full finite first-fire correctness of Mazoyer's explicit six-state table. -/
theorem synchronizes (N : ℕ) (hN : 2 < N) : SynchronizesAt N (2 * N) := by
  constructor
  · intro i hi
    rw [finite_eq_state N (by omega) (2 * N) (by omega) i hi]
    simpa [ColorAt] using firing_squad N hN i hi
  · intro t ht i hi
    rw [finite_eq_state N (by omega) t (by omega) i hi]
    exact first_fire N hN ht hi

/-- The table also has the required absence-of-general quiescence property,
including at the fixed exterior boundaries. -/
theorem nextFrom_quiescent (n : ℕ) :
    nextFrom L (List.replicate n L) = List.replicate n L := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, nextFrom, ih]

theorem finiteUpdate_quiescent (n : ℕ) :
    finiteUpdate (List.replicate n L) = List.replicate n L := nextFrom_quiescent n

/-- The genuinely uninitiated finite process. -/
def dormantRow (n : ℕ) : ℕ → List Color
  | 0 => List.replicate n L
  | t + 1 => finiteUpdate (dormantRow n t)

theorem dormantRow_quiescent (n t : ℕ) : dormantRow n t = List.replicate n L := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dormantRow, ih, finiteUpdate_quiescent]

theorem dormantRow_no_fire {n t i : ℕ} (hi : i < n) : cell (dormantRow n t) i ≠ F := by
  rw [dormantRow_quiescent]
  simp [cell, hi]

end TuranUniversality.Computation.Mazoyer
