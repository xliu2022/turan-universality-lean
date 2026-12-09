module

public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # The actual inner payload supported on ambiguous vertices

The support is the finite set of right-hand vertices of the actual disjoint
sum carrier. Only weights on this support need to be nonnegative. The graph
and its isolated vertices are retained throughout the normalization.
-/

namespace TuranUniversality.StructuralThree.AmbiguousInnerSupport

open scoped BigOperators

universe u v

/-- The actual finite set of ambiguous vertices. -/
def support (Declared : Type u) (Amb : Type v)
    [DecidableEq Declared] [DecidableEq Amb] [Fintype Amb] : Finset (Declared ⊕ Amb) :=
  Finset.univ.image Sum.inr

variable {Declared : Type u} {Amb : Type v}
  [DecidableEq Declared] [DecidableEq Amb] [Fintype Amb]

theorem mem_support_iff (s : Declared ⊕ Amb) :
    s ∈ support Declared Amb ↔ ∃ a, Sum.inr a = s := by
  simp [support]

@[simp] theorem inr_mem_support (a : Amb) : Sum.inr a ∈ support Declared Amb := by
  simp [support]

@[simp] theorem inl_not_mem_support (d : Declared) : Sum.inl d ∉ support Declared Amb := by
  simp [support]

theorem innerMass_support (x : Declared → ℝ) (a : Amb → ℝ) :
    innerMass (support Declared Amb) (Sum.elim x a) = ∑ v, a v := by
  unfold innerMass support
  rw [Finset.sum_image]
  · simp only [Sum.elim_inr]
  · intro i _ j _ hij
    exact Sum.inr.inj hij

theorem weights_nonneg_on_support (x : Declared → ℝ) (a : Amb → ℝ)
    (ha : ∀ v, 0 ≤ a v) : ∀ v ∈ support Declared Amb, 0 ≤ Sum.elim x a v := by
  intro v hv
  obtain ⟨j, rfl⟩ := (mem_support_iff v).mp hv
  exact ha j

variable [Fintype Declared]

/-- Exact factorization on the actual carrier, also at zero ambiguous mass. -/
theorem edgePolynomial_factor (J : RGraph (Declared ⊕ Amb) 3)
    (hU : ∀ e ∈ J.edges, e ⊆ support Declared Amb)
    (x : Declared → ℝ) (a : Amb → ℝ) (ha : ∀ v, 0 ≤ a v) :
    J.edgePolynomial (Sum.elim x a) =
      innerCoefficient J (support Declared Amb) (Sum.elim x a) * (∑ v, a v) ^ 3 := by
  simpa only [innerMass_support] using
    edgePolynomial_three_eq_innerCoefficient_mul J (support Declared Amb) hU
      (Sum.elim x a) (weights_nonneg_on_support x a ha)

/-- The factorial-normalized Lagrangian bound gives the unnormalized
coefficient bound with the required factor six. -/
theorem innerCoefficient_le (J : RGraph (Declared ⊕ Amb) 3)
    (hU : ∀ e ∈ J.edges, e ⊆ support Declared Amb)
    (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ) (ha : ∀ v, 0 ≤ a v)
    (hJ : J.lagrangian ≤ 6 * u) :
    innerCoefficient J (support Declared Amb) (Sum.elim x a) ≤ u := by
  have h := innerCoefficient_three_le_lagrangian J (support Declared Amb) hU
    (Sum.elim x a) (weights_nonneg_on_support x a ha)
  linarith

/-- A genuine supported inner graph contributes at most `u` times the cube
of the actual ambiguous mass. No sign assumption on declared weights is used. -/
theorem edgePolynomial_le (J : RGraph (Declared ⊕ Amb) 3)
    (hU : ∀ e ∈ J.edges, e ⊆ support Declared Amb)
    (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ) (ha : ∀ v, 0 ≤ a v)
    (hJ : J.lagrangian ≤ 6 * u) :
    J.edgePolynomial (Sum.elim x a) ≤ u * (∑ v, a v) ^ 3 := by
  rw [edgePolynomial_factor J hU x a ha]
  exact mul_le_mul_of_nonneg_right (innerCoefficient_le J hU x a u ha hJ)
    (pow_nonneg (Finset.sum_nonneg fun v _ => ha v) 3)

theorem edgePolynomial_eq_zero_of_mass_zero (J : RGraph (Declared ⊕ Amb) 3)
    (hU : ∀ e ∈ J.edges, e ⊆ support Declared Amb)
    (x : Declared → ℝ) (a : Amb → ℝ) (ha : ∀ v, 0 ≤ a v)
    (hmass : (∑ v, a v) = 0) : J.edgePolynomial (Sum.elim x a) = 0 := by
  rw [edgePolynomial_factor J hU x a ha, hmass]
  simp

end TuranUniversality.StructuralThree.AmbiguousInnerSupport
