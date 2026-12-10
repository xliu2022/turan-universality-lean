module

public import TuranUniversality.StructuralThree.MacroMaximum
public import TuranUniversality.StructuralThree.CappedCoarse

@[expose] public section

/-! # The attained macro density is strictly below one

The literal module corrections satisfy the complete one-root link budget.
There is no data-only cubic in the macro polynomial. Positive total data
mass therefore leaves a cubic gap below one; at zero data mass the finite
root clique gives a strict gap instead.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The complete ordinary mass budget for the actual macro polynomial. -/
theorem phi_le_complete_budget (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) :
    S.phi z y ≤ coeffA (Fintype.card Roots)*(rootMass z)^3 +
      coeffB (Fintype.card Roots)*(rootMass z)^2*typeMass y +
      rootMass z*(typeMass y)^2/2 := by
  have h := S.cappedPhi_le_single_code z y 0 hq hz hy (by norm_num)
  have ht := S.type_main_add_correction_le z y hz hy
  have hv : 0 ≤ rootMass z / 12 * rootVariance Finset.univ z :=
    mul_nonneg (div_nonneg (Finset.sum_nonneg fun r _ => hz r) (by norm_num))
      (rootVariance_univ_nonneg z)
  simp only [cappedPhi, phi, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
    add_zero] at h
  unfold phi
  linarith

/-- Every probability vector has macro value strictly below one sixth. -/
theorem jointPhi_lt_one_sixth (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : ProbabilityWeights p)
    (hq : 8 ≤ Fintype.card Roots) : S.jointPhi p < 1/6 := by
  let z : Roots → ℝ := fun r => p (Sum.inl r)
  let y : Kinds → ℝ := fun A => p (Sum.inr A)
  have hz : ∀ r, 0 ≤ z r := fun r => hp.1 (Sum.inl r)
  have hy : ∀ A, 0 ≤ y A := fun A => hp.1 (Sum.inr A)
  have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hm : rootMass z + typeMass y = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hp.2
  have hqr : (2:ℝ) < Fintype.card Roots := by exact_mod_cast (show 2 < Fintype.card Roots by omega)
  have ha := coeffA_lt_one_sixth (Fintype.card Roots) hqr
  have hb := coeffB_lt_one_half (Fintype.card Roots) (by linarith)
  have h := S.phi_le_complete_budget z y hq hz hy
  change S.phi z y < 1/6
  by_cases hv0 : typeMass y = 0
  · have hs1 : rootMass z = 1 := by linarith
    have h' : S.phi z y ≤ coeffA (Fintype.card Roots) := by
      simpa only [hv0, hs1, one_pow, mul_zero, mul_one, zero_pow (by decide : 2 ≠ 0),
        zero_div, add_zero] using h
    exact h'.trans_lt ha
  · have hvpos : 0 < typeMass y := lt_of_le_of_ne hv (Ne.symm hv0)
    have hroot := mul_le_mul_of_nonneg_right ha.le (pow_nonneg hs 3)
    have hcode := mul_le_mul_of_nonneg_right hb.le (mul_nonneg (sq_nonneg (rootMass z)) hv)
    have hid : (rootMass z)^3/6+(rootMass z)^2*typeMass y/2+
        rootMass z*(typeMass y)^2/2 = (1-(typeMass y)^3)/6 := by
      have hs' : rootMass z = 1-typeMass y := by linarith
      rw [hs']
      ring
    have hc := pow_pos hvpos 3
    nlinarith only [h, hroot, hcode, hid, hc]

variable [Nonempty (Roots ⊕ Kinds)]

theorem six_macroMaximum_lt_one (S : ScalarData Roots Kinds Modules)
    (hq : 8 ≤ Fintype.card Roots) : 6*S.macroMaximum < 1 := by
  have h := S.jointPhi_lt_one_sixth S.maximumWeights S.maximumWeights_probability hq
  change S.macroMaximum < 1/6 at h
  linarith

end TuranUniversality.StructuralThree.ScalarData
