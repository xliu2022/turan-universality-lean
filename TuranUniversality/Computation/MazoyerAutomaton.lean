module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn
public import Lean.Elab.Tactic.Omega

/-!
# Mazoyer's six-state firing-squad transition rule

This file translates the actual transition table and half-line dynamics from
Jean Duprat's `autom.v` (1997; Coq contribution 1999).  The exact source is
archived under `docs/reference/mazoyer-duprat-firing-squad/`, at upstream commit
`821676dce0353798b0651d058ffb22b65fb09097` of
<https://github.com/rocq-archive/firing-squad>.

The translated material is distributed under LGPL-2.1-or-later; see the
archived `LICENSE` and `ORIGIN.json`.  These are new Lean proofs, not a bridge
to an external Coq correctness assertion.  In particular there is no axiom
corresponding to the Coq parameter `N` or its assumption `2 < N`.

The finite interval has cells `0, ..., N`, a fixed left exterior `L`, and a
fixed right exterior `G`.  The half-line model adds `G,C` at `N+1,N+2`.
No all-width synchronization theorem is asserted in this foundational file.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

/-- The exact six colours of Mazoyer's automaton. -/
inductive Color where
  | A | B | C | L | G | F
  deriving DecidableEq, Repr

instance colorFintype : Fintype Color where
  elems := {.A, .B, .C, .L, .G, .F}
  complete s := by cases s <;> simp

open Color

/-- A six-entry row, with columns in the upstream order `A B C L G F`. -/
def choose (a b c l g f : Color) : Color → Color
  | A => a | B => b | C => c | L => l | G => g | F => f

/-- The full 216-entry local table; arguments are left, centre, right.
Each displayed row fixes the first two arguments and lists the six possible
right-neighbour outputs in `A B C L G F` order. -/
def transition (left center right : Color) : Color :=
  match left, center with
  | A, A => choose A B C A B F right
  | B, A => choose F G C G C F right
  | C, A => choose A A A A A A right
  | L, A => choose A L G A F F right
  | G, A => choose C C C C C C right
  | F, A => choose F F F F F F right
  | A, B => choose B B L G F F right
  | B, B => choose A B C G B F right
  | C, B => choose A F F L L F right
  | L, B => choose G B L F B F right
  | G, B => choose C F B C G F right
  | F, B => choose F F F F F F right
  | A, C => choose B B B B B B right
  | B, C => choose F F C C G F right
  | C, C => choose A B C C B F right
  | L, C => choose A G C C G F right
  | G, C => choose B B B B B B right
  | F, C => choose F F F F F F right
  | A, L => choose L L L G C F right
  | B, L => choose L L L L L L right
  | C, L => choose L L L A G F right
  | L, L => choose L L L L L L right
  | G, L => choose L L L C A F right
  | F, L => choose L L L L L L right
  | A, G => choose G G G B F G right
  | B, G => choose G G G B G G right
  | C, G => choose G G G A A G right
  | L, G => choose G G G A F G right
  | G, G => choose G G G B F G right
  | F, G => choose G G G F F G right
  | A, F => choose F F F F F F right
  | B, F => choose F F F F F F right
  | C, F => choose F F F F F F right
  | L, F => choose F F F F F F right
  | G, F => choose F F F F F F right
  | F, F => choose F F F F F F right

@[simp] theorem transition_quiescent (r : Color) : transition L L r = L := by
  cases r <;> rfl

@[simp] theorem transition_fire (l r : Color) : transition l F r = F := by
  cases l <;> cases r <;> rfl

@[simp] theorem transition_general_A (l : Color) : transition l G A = G := by
  cases l <;> rfl

@[simp] theorem transition_general_B (l : Color) : transition l G B = G := by
  cases l <;> rfl

@[simp] theorem transition_general_C (l : Color) : transition l G C = G := by
  cases l <;> rfl

/-- Exact finite table membership, suitable for a finite window compiler. -/
def LocalStep (left center right next : Color) : Prop :=
  transition left center right = next

instance localStepDecidable (l c r n : Color) : Decidable (LocalStep l c r n) :=
  inferInstanceAs (Decidable (transition l c r = n))

theorem localStep_deterministic {l c r b b' : Color}
    (h : LocalStep l c r b) (h' : LocalStep l c r b') : b = b' := h.symm.trans h'

/-- Duprat's initial half-line, including the two right boundary sentinels. -/
def initial (N : ℕ) : ℕ → Color
  | 0 => G
  | x + 1 => if x = N then G else if x = N + 1 then C else L

/-- The synchronous half-line update, with fixed left exterior `L`. -/
def update (row : ℕ → Color) : ℕ → Color
  | 0 => transition L (row 0) (row 1)
  | x + 1 => transition (row x) (row (x + 1)) (row (x + 2))

/-- The actual trajectory, with arbitrary `N` as a parameter. -/
def state (N : ℕ) : ℕ → ℕ → Color
  | 0 => initial N
  | t + 1 => update (state N t)

@[simp] theorem state_zero (N x : ℕ) : state N 0 x = initial N x := rfl

theorem state_step (N t x : ℕ) :
    state N (t + 1) (x + 1) =
      transition (state N t x) (state N t (x + 1)) (state N t (x + 2)) := rfl

theorem state_boundary (N t : ℕ) :
    state N (t + 1) 0 = transition L (state N t 0) (state N t 1) := rfl

@[simp] theorem initial_general (N : ℕ) : initial N 0 = G := rfl

@[simp] theorem initial_right_general (N : ℕ) : initial N (N + 1) = G := by
  simp [initial]

@[simp] theorem initial_right_C (N : ℕ) : initial N (N + 2) = C := by
  simp [initial]

theorem initial_soldier {N x : ℕ} (hx : 0 < x) (hN : x ≤ N) :
    initial N x = L := by
  cases x with
  | zero => omega
  | succ x =>
    have h₁ : x ≠ N := by omega
    have h₂ : x ≠ N + 1 := by omega
    simp [initial, h₁, h₂]

theorem initial_exterior {N x : ℕ} (hx : N + 2 < x) : initial N x = L := by
  cases x with
  | zero => omega
  | succ x =>
    have h₁ : x ≠ N := by omega
    have h₂ : x ≠ N + 1 := by omega
    simp [initial, h₁, h₂]

/-- A table-legal half-line trajectory from the given initial row is the
defined trajectory.  This proves uniqueness from actual local checks. -/
theorem trajectory_unique (N : ℕ) (rows : ℕ → ℕ → Color)
    (h0 : rows 0 = initial N)
    (hstep : ∀ t, rows (t + 1) = update (rows t)) : rows = state N := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih => rw [hstep, ih]; rfl

/-- Fire is absorbing at every actual cell. -/
theorem fire_persists_one {N t x : ℕ} (h : state N t x = F) :
    state N (t + 1) x = F := by
  cases x with
  | zero => rw [state_boundary, h, transition_fire]
  | succ x => rw [state_step, h, transition_fire]

theorem fire_persists {N t s x : ℕ} (hts : t ≤ s) (h : state N t x = F) :
    state N s x = F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  clear hts
  induction d with
  | zero => simpa using h
  | succ d ih => exact fire_persists_one ih

/-- The non-firing apex row in the geometric proof implies absence of any
earlier fire.  Thus full first-fire synchronization follows from that apex
row, rather than requiring a second geometric induction. -/
theorem no_fire_before_general {N T x : ℕ} (hG : state N T x = G)
    {t : ℕ} (ht : t ≤ T) : state N t x ≠ F := by
  intro hF
  have h := fire_persists ht hF
  rw [hG] at h
  cases h

/-- Quiescence propagates through a triangle until a signal can arrive from
the left.  The table is independent of the right neighbour when left and
centre are both `L`. -/
theorem quiescent_triangle (N t x d : ℕ)
    (h : ∀ i, i ≤ d → state N t (x + i) = L) :
    ∀ dt dx, dt ≤ dx → dx ≤ d → state N (t + dt) (x + dx) = L := by
  intro dt
  induction dt with
  | zero => intro dx _ hdx; simpa using h dx hdx
  | succ dt ih =>
    intro dx hdt hdx
    obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
    have ht : t + (dt + 1) = (t + dt) + 1 := by omega
    have hx : x + (dy + 1) = (x + dy) + 1 := by omega
    rw [ht, hx, state_step, ih dy (by omega) (by omega)]
    have hc : state N (t + dt) ((x + dy) + 1) = L := by
      simpa [Nat.add_assoc] using ih (dy + 1) (by omega) hdx
    rw [hc, transition_quiescent]

end TuranUniversality.Computation.Mazoyer
