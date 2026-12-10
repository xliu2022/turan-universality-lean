module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Actual finite effective transfer energy

Edges retain independent identifiers, so parallel physical incidences are
not identified. A unit edge may be traversed in either direction; a doubling
edge may only be traversed from its source to its target. Missing required
incidences ground their positions. The energy is the actual finite sum of
transfer-error squares and grounded mass squares.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.EffectiveEnergy

universe u v

structure Network (V : Type u) (E : Type v) [DecidableEq V] [DecidableEq E] where
  edges : Finset E
  source : E → V
  target : E → V
  doubling : E → Bool
  grounded : Finset V

variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E]

def Network.gain (N : Network V E) (e : E) : ℝ :=
  if N.doubling e then 2 else 1

def Network.residual (N : Network V E) (x : V → ℝ) (e : E) : ℝ :=
  N.gain e * x (N.source e) - x (N.target e)

def Network.energy (N : Network V E) (x : V → ℝ) : ℝ :=
  (∑ e ∈ N.edges, (N.residual x e) ^ 2) + ∑ v ∈ N.grounded, (x v) ^ 2

/-- The reverse alternative exists only for an actual unit edge. -/
def Network.Traverses (N : Network V E) (e : E) (a b : V) : Prop :=
  e ∈ N.edges ∧
    ((N.source e = a ∧ N.target e = b) ∨
      (N.doubling e = false ∧ N.source e = b ∧ N.target e = a))

def Network.Step (N : Network V E) (a b : V) : Prop :=
  ∃ e, N.Traverses e a b

def Network.Reachable (N : Network V E) (a b : V) : Prop :=
  Relation.ReflTransGen N.Step a b

/-- The signed error in the actual traversal direction. Reversing a unit
edge changes its sign, while preserving its square. -/
def Network.stepError (N : Network V E) (x : V → ℝ) (e : E) (a b : V) : ℝ :=
  if N.doubling e then 2 * x a - x b else x a - x b

theorem Network.energy_nonneg (N : Network V E) (x : V → ℝ) : 0 ≤ N.energy x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Network.residual_sq_le_energy (N : Network V E) (x : V → ℝ)
    {e : E} (he : e ∈ N.edges) : (N.residual x e) ^ 2 ≤ N.energy x := by
  have h := Finset.single_le_sum (s := N.edges) (f := fun e => (N.residual x e) ^ 2)
    (fun e _ => sq_nonneg _) he
  have hg : 0 ≤ ∑ v ∈ N.grounded, (x v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (le_add_of_nonneg_right hg)

theorem Network.ground_sq_le_energy (N : Network V E) (x : V → ℝ)
    {a : V} (ha : a ∈ N.grounded) : (x a) ^ 2 ≤ N.energy x := by
  have h := Finset.single_le_sum (s := N.grounded) (f := fun v => (x v) ^ 2)
    (fun _ _ => sq_nonneg _) ha
  have he : 0 ≤ ∑ e ∈ N.edges, (N.residual x e) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (le_add_of_nonneg_left he)

/-- Injectively selecting actual edge identifiers never increases the
sum of squared transfer residuals. -/
theorem Network.sum_residual_sq_le_energy {I : Type*} [Fintype I]
    (N : Network V E) (x : V → ℝ) (f : I → E)
    (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ N.edges) :
    (∑ i, (N.residual x (f i)) ^ 2) ≤ N.energy x := by
  classical
  calc
    (∑ i, (N.residual x (f i)) ^ 2) =
        ∑ e ∈ Finset.univ.image f, (N.residual x e) ^ 2 := by
      rw [Finset.sum_image hinj.injOn]
    _ ≤ ∑ e ∈ N.edges, (N.residual x e) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact hmem i
      · exact fun _ _ _ => sq_nonneg _
    _ ≤ N.energy x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Network.energy_eq_zero_iff (N : Network V E) (x : V → ℝ) :
    N.energy x = 0 ↔
      (∀ e ∈ N.edges, N.residual x e = 0) ∧ (∀ a ∈ N.grounded, x a = 0) := by
  unfold Network.energy
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.sum_sq_eq_zero_iff]

theorem Network.Traverses.pair_eq {N : Network V E} {e : E} {a b : V}
    (h : N.Traverses e a b) : s(a, b) = s(N.source e, N.target e) := by
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

theorem Network.Traverses.stepError_sq {N : Network V E} {e : E} {a b : V}
    (h : N.Traverses e a b) (x : V → ℝ) :
    (N.stepError x e a b) ^ 2 = (N.residual x e) ^ 2 := by
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨ht, rfl, rfl⟩
  · cases ht : N.doubling e <;> simp [Network.stepError, Network.residual, Network.gain, ht]
  · simp [Network.stepError, Network.residual, Network.gain, ht]
    ring

/-- Nonnegative source mass is enough for one-sided propagation; no
product of accumulated gains or inverse gains is required. -/
theorem Network.difference_le_stepError (N : Network V E) (x : V → ℝ)
    (e : E) (a b : V) (ha : 0 ≤ x a) : x a - x b ≤ N.stepError x e a b := by
  cases ht : N.doubling e <;> simp [Network.stepError, ht]
  linarith

theorem Network.forward_step (N : Network V E) {e : E} (he : e ∈ N.edges) :
    N.Step (N.source e) (N.target e) :=
  ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

theorem Network.reverse_unit_step (N : Network V E) {e : E}
    (he : e ∈ N.edges) (hu : N.doubling e = false) :
    N.Step (N.target e) (N.source e) :=
  ⟨e, he, Or.inr ⟨hu, rfl, rfl⟩⟩

theorem Network.residual_doubling (N : Network V E) (x : V → ℝ) {e : E}
    (he : N.doubling e = true) :
    N.residual x e = 2 * x (N.source e) - x (N.target e) := by
  simp [Network.residual, Network.gain, he]

/-- Cauchy--Schwarz in the form used for a finite directed path or cycle. -/
theorem square_le_count_energy {I : Type*} [Fintype I]
    (f : I → ℝ) (d : ℝ) (hd : 0 ≤ d) (hs : d ≤ ∑ i, f i) :
    d ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, (f i) ^ 2 := by
  have hsum : d ^ 2 ≤ (∑ i, f i) ^ 2 :=
    (sq_le_sq₀ hd (hd.trans hs)).mpr hs
  exact hsum.trans (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f))

/-- A lower mass at each distinct predecessor converts a path-length
Cauchy estimate into the cubic barrier. -/
theorem mass_energy_barrier (r d k v D : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hdrop : d ^ 2 ≤ k * D) (hmass : k * r ≤ v) : r * d ^ 2 ≤ v * D := by
  calc
    r * d ^ 2 ≤ r * (k * D) := mul_le_mul_of_nonneg_left hdrop hr
    _ = (k * r) * D := by ring
    _ ≤ v * D := mul_le_mul_of_nonneg_right hmass hD

/-- The horizontal two-copy inequality, valid for arbitrary real masses. -/
theorem horizontal_copy_bound (c p d : ℝ) :
    (c - d) ^ 2 ≤ 2 * ((c - p) ^ 2 + (p - d) ^ 2) := by
  nlinarith [sq_nonneg (c - 2 * p + d)]

/-- A complete time component has two coherent unit copies and one
actual star residual. -/
theorem vertical_copy_bound (c h b d : ℝ) :
    (2 * c - d) ^ 2 ≤
      3 * ((c - h) ^ 2 + (c - b) ^ 2 + (h + b - d) ^ 2) := by
  nlinarith [sq_nonneg (h - b), sq_nonneg (c - 2 * h - b + d),
    sq_nonneg (c - h - 2 * b + d)]

/-- The two-center incomplete-component estimate used by the physical
to effective energy calculation. The energies U and W are disjoint sums. -/
theorem incomplete_component_bound (c d U W : ℝ)
    (hc : c ^ 2 ≤ 2 * U) (hd : (d - c) ^ 2 ≤ 3 * W) :
    c ^ 2 + d ^ 2 ≤ 6 * (U + W) := by
  nlinarith [sq_nonneg (2 * c - d)]

end TuranUniversality.StructuralThree.EffectiveEnergy
