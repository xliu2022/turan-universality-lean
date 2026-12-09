module

public import TuranUniversality.StructuralThree.RootAveraging
public import TuranUniversality.StructuralThree.CorrectionBounds

@[expose] public section

/-! # An explicit reference weighting for the three-uniform macro polynomial

All types receive weight `1 / (2q)`, and the remaining mass is distributed
uniformly over the actual roots. The score is evaluated from the genuine
code and module polynomial. This file makes no assumption about the value
of its maximum or about a family with a varying number of roots.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

/-- The exact scaled remainder of the uniform trial before module corrections. -/
noncomputable def referenceRemainder (m q : ℝ) : ℝ :=
  -m ^ 3 / 48 - m ^ 3 / (16 * q) - m ^ 3 / (24 * q ^ 2) +
    3 * m ^ 2 / 16 + m ^ 2 / (4 * q) - m / 2

/-- An explicit natural-number error constant; its size is not optimized. -/
def referenceErrorConstant (m K L : ℕ) : ℕ := m ^ 3 + m ^ 2 + m + K * L * m ^ 2

theorem abs_referenceRemainder_le (m q : ℝ) (hm : 0 ≤ m) (hq : 1 ≤ q) :
    |referenceRemainder m q| ≤ m ^ 3 + m ^ 2 + m := by
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have h1 : m ^ 3 / (16 * q) ≤ m ^ 3 / 16 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have h2 : m ^ 3 / (24 * q ^ 2) ≤ m ^ 3 / 24 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have h3 : m ^ 2 / (4 * q) ≤ m ^ 2 / 4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    nlinarith
  have h10 : 0 ≤ m ^ 3 / (16 * q) := by positivity
  have h20 : 0 ≤ m ^ 3 / (24 * q ^ 2) := by positivity
  have h30 : 0 ≤ m ^ 2 / (4 * q) := by positivity
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm _
  unfold referenceRemainder
  rw [abs_le]
  constructor <;> linarith only [hm, hm2, hm3, h1, h2, h3, h10, h20, h30]

private theorem reference_mainTerm_lower (m q C a : ℝ) (hm : 1 ≤ m) (hq : 0 < q)
    (hlarge : 16 * C ≤ q)
    (herror : |a - (coeffA q + m / (8 * q ^ 2))| ≤ C / q ^ 3) :
    coeffA q + m / (16 * q ^ 2) ≤ a := by
  have hCm : 16 * C ≤ m * q := by
    have hmq := mul_le_mul_of_nonneg_right hm (le_of_lt hq)
    nlinarith only [hlarge, hmq]
  have herr : C / q ^ 3 ≤ m / (16 * q ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hCm (sq_nonneg q)]
  have hlo := (abs_le.mp herror).1
  have hhalf : m / (8 * q ^ 2) = 2 * (m / (16 * q ^ 2)) := by ring
  linarith only [herr, hlo, hhalf]

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

namespace ScalarData

noncomputable def referenceTypes (_S : ScalarData Roots Kinds Modules) : Kinds → ℝ :=
  fun _ => 1 / (2 * (Fintype.card Roots : ℝ))

noncomputable def referenceRoots (_S : ScalarData Roots Kinds Modules) : Roots → ℝ :=
  fun _ => (1 - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) /
    (Fintype.card Roots : ℝ)

noncomputable def referenceWeights (S : ScalarData Roots Kinds Modules) :
    Roots ⊕ Kinds → ℝ := Sum.elim S.referenceRoots S.referenceTypes

omit [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] in
theorem referenceTypes_nonneg (S : ScalarData Roots Kinds Modules) :
    ∀ A, 0 ≤ S.referenceTypes A := by
  intro A
  unfold referenceTypes
  positivity

omit [Fintype Modules] [DecidableEq Modules] in
theorem referenceRoots_nonneg (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots) :
    ∀ r, 0 ≤ S.referenceRoots r := by
  have hq0 : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hmq' : (Fintype.card Kinds : ℝ) ≤ Fintype.card Roots := by exact_mod_cast hmq
  have hv : (Fintype.card Kinds : ℝ) / (2 * Fintype.card Roots) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  intro r
  exact div_nonneg (sub_nonneg.mpr hv) (le_of_lt hq0)

omit [Fintype Modules] [DecidableEq Modules] in
theorem typeMass_referenceTypes (S : ScalarData Roots Kinds Modules) :
    typeMass S.referenceTypes =
      (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ)) := by
  simp [typeMass, referenceTypes, div_eq_mul_inv]

omit [Fintype Modules] [DecidableEq Modules] in
theorem rootMass_referenceRoots (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) :
    rootMass S.referenceRoots =
      1 - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ)) := by
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  simp only [rootMass, referenceRoots, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hq0

omit [Fintype Modules] [DecidableEq Modules] in
theorem rootMass_referenceRoots_le_one (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) : rootMass S.referenceRoots ≤ 1 := by
  rw [S.rootMass_referenceRoots hq]
  have h : (0 : ℝ) ≤ (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ)) := by
    positivity
  linarith

omit [Fintype Modules] [DecidableEq Modules] in
theorem reference_probabilityWeights (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots) :
    ProbabilityWeights S.referenceWeights := by
  constructor
  · intro v
    cases v with
    | inl r => exact S.referenceRoots_nonneg hq hmq r
    | inr A => exact S.referenceTypes_nonneg A
  · rw [Fintype.sum_sum_type]
    change rootMass S.referenceRoots + typeMass S.referenceTypes = 1
    rw [S.rootMass_referenceRoots hq, S.typeMass_referenceTypes]
    ring

omit [Fintype Modules] [DecidableEq Modules] in
theorem referenceRoots_blockConstant (S : ScalarData Roots Kinds Modules) :
    S.BlockConstant S.referenceRoots := fun _ _ _ => rfl

omit [Fintype Modules] [DecidableEq Modules] in
theorem rootVariance_referenceRoots (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) : rootVariance Finset.univ S.referenceRoots = 0 := by
  unfold rootVariance
  change (∑ r, (S.referenceRoots r - rootMass S.referenceRoots /
    (Fintype.card Roots : ℝ)) ^ 2) = 0
  rw [S.rootMass_referenceRoots hq]
  simp only [referenceRoots, sub_self, zero_pow (by omega : 2 ≠ 0), Finset.sum_const_zero]

omit [Fintype Modules] [DecidableEq Modules] in
theorem centeredCubes_referenceRoots (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) : centeredCubes Finset.univ S.referenceRoots = 0 := by
  unfold centeredCubes
  change (∑ r, (S.referenceRoots r - rootMass S.referenceRoots /
    (Fintype.card Roots : ℝ)) ^ 3) = 0
  rw [S.rootMass_referenceRoots hq]
  simp only [referenceRoots, sub_self, zero_pow (by omega : 3 ≠ 0), Finset.sum_const_zero]

omit [Fintype Modules] in
/-- The actual root count of an indexed block appears in its trial weight. -/
theorem moduleWeight_referenceRoots (S : ScalarData Roots Kinds Modules) (e : Modules) :
    S.moduleWeight S.referenceRoots e =
      (S.moduleRoots e).card *
        (1 - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) /
          (Fintype.card Roots : ℝ) := by
  simp [moduleWeight, referenceRoots, mul_div_assoc]

omit [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] in
/-- Exact module correction on the uniform type weights, using its actual
domain, left-side, and right-side cardinalities. -/
theorem moduleCorrection_referenceTypes (S : ScalarData Roots Kinds Modules) (e : Modules) :
    (S.modules e).correction S.referenceTypes =
      (((S.modules e).leftTypes ∪ (S.modules e).rightTypes).card / 2 -
        (S.modules e).leftTypes.card * (S.modules e).rightTypes.card) /
          (4 * (Fintype.card Roots : ℝ) ^ 2) := by
  simp only [ModuleData.correction, referenceTypes, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The exact reference score, including the genuine module correction. -/
theorem phi_reference_identity (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) :
    S.phi S.referenceRoots S.referenceTypes = coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) +
      referenceRemainder (Fintype.card Kinds) (Fintype.card Roots) /
        (Fintype.card Roots : ℝ) ^ 3 + S.correction S.referenceRoots S.referenceTypes := by
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hmass : rootMass S.referenceRoots + typeMass S.referenceTypes = 1 := by
    rw [S.rootMass_referenceRoots hq, S.typeMass_referenceTypes]
    ring
  rw [S.phi_centered_expansion S.referenceRoots S.referenceTypes
    S.referenceRoots_blockConstant hq hmass, S.typeMass_referenceTypes,
    S.rootMass_referenceRoots hq, S.rootVariance_referenceRoots hq,
    S.centeredCubes_referenceRoots hq]
  simp only [referenceTypes, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_zero, zero_div, sub_zero, add_zero]
  unfold referenceRemainder
  field_simp
  ring

/-- The actual module correction is of order `q⁻³` at the reference weights,
with an explicit coefficient from the number and sizes of indexed blocks. -/
theorem abs_correction_reference_le (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    |S.correction S.referenceRoots S.referenceTypes| ≤
      (Fintype.card Modules : ℝ) * L * (Fintype.card Kinds : ℝ) ^ 2 /
        (4 * (Fintype.card Roots : ℝ) ^ 3) := by
  have hq0 : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hqne := ne_of_gt hq0
  have h := S.abs_correction_le S.referenceRoots S.referenceTypes L
    (S.referenceRoots_nonneg hq hmq) S.referenceTypes_nonneg hL
  rw [S.rootVariance_referenceRoots hq, Real.sqrt_zero, add_zero,
    S.typeMass_referenceTypes] at h
  calc
    |S.correction S.referenceRoots S.referenceTypes| ≤
        (Fintype.card Modules : ℝ) * L *
          (rootMass S.referenceRoots / (Fintype.card Roots : ℝ)) *
            ((Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 := h
    _ ≤ (Fintype.card Modules : ℝ) * L * (1 / (Fintype.card Roots : ℝ)) *
        ((Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 := by
      gcongr
      exact S.rootMass_referenceRoots_le_one hq
    _ = _ := by field_simp; ring

/-- A uniform, explicit absolute error estimate for the genuine trial score. -/
theorem abs_phi_reference_sub_le (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    |S.phi S.referenceRoots S.referenceTypes -
      (coeffA (Fintype.card Roots) +
        (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2))| ≤
      (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) /
        (Fintype.card Roots : ℝ) ^ 3 := by
  have hq0 : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ Fintype.card Roots := by exact_mod_cast hq
  have hrem := abs_referenceRemainder_le (Fintype.card Kinds) (Fintype.card Roots)
    (Nat.cast_nonneg _) hq1
  have hcor := S.abs_correction_reference_le L hq hmq hL
  have hcor' : |S.correction S.referenceRoots S.referenceTypes| ≤
      (Fintype.card Modules : ℝ) * L * (Fintype.card Kinds : ℝ) ^ 2 /
        (Fintype.card Roots : ℝ) ^ 3 := by
    apply hcor.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith only [pow_pos hq0 3]
  rw [S.phi_reference_identity hq]
  have hid : coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) +
      referenceRemainder (Fintype.card Kinds) (Fintype.card Roots) /
        (Fintype.card Roots : ℝ) ^ 3 + S.correction S.referenceRoots S.referenceTypes -
      (coeffA (Fintype.card Roots) +
        (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2)) =
      referenceRemainder (Fintype.card Kinds) (Fintype.card Roots) /
        (Fintype.card Roots : ℝ) ^ 3 + S.correction S.referenceRoots S.referenceTypes := by ring
  rw [hid]
  calc
    |referenceRemainder (Fintype.card Kinds) (Fintype.card Roots) /
        (Fintype.card Roots : ℝ) ^ 3 + S.correction S.referenceRoots S.referenceTypes| ≤
      |referenceRemainder (Fintype.card Kinds) (Fintype.card Roots) /
        (Fintype.card Roots : ℝ) ^ 3| + |S.correction S.referenceRoots S.referenceTypes| :=
          abs_add_le _ _
    _ ≤ ((Fintype.card Kinds : ℝ) ^ 3 + (Fintype.card Kinds : ℝ) ^ 2 +
        Fintype.card Kinds) / (Fintype.card Roots : ℝ) ^ 3 +
        (Fintype.card Modules : ℝ) * L * (Fintype.card Kinds : ℝ) ^ 2 /
          (Fintype.card Roots : ℝ) ^ 3 := by
      apply add_le_add _ hcor'
      rw [abs_div, abs_of_pos (pow_pos hq0 _)]
      exact div_le_div_of_nonneg_right hrem (by positivity)
    _ = _ := by simp only [referenceErrorConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]; ring

theorem reference_lower (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) -
      (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) /
        (Fintype.card Roots : ℝ) ^ 3 ≤ S.phi S.referenceRoots S.referenceTypes := by
  have h := (abs_le.mp (S.abs_phi_reference_sub_le L hq hmq hL)).1
  linarith only [h]

/-- The finite threshold `q ≥ 16C` leaves at least half the leading gain. -/
theorem reference_improvement (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (16 * (Fintype.card Roots : ℝ) ^ 2) ≤
        S.phi S.referenceRoots S.referenceTypes := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  have hq : 0 < Fintype.card Roots := lt_of_lt_of_le hm hmq
  apply reference_mainTerm_lower
    (Fintype.card Kinds) (Fintype.card Roots)
    (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L)
    (S.phi S.referenceRoots S.referenceTypes)
  · exact_mod_cast hm
  · exact_mod_cast hq
  · exact_mod_cast hlarge
  · exact S.abs_phi_reference_sub_le L hq hmq hL

theorem coeffA_lt_reference (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    coeffA (Fintype.card Roots) < S.phi S.referenceRoots S.referenceTypes := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hm0 : (0 : ℝ) < Fintype.card Kinds := by exact_mod_cast hm
  have hq0 : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hgain : (0 : ℝ) <
      (Fintype.card Kinds : ℝ) / (16 * (Fintype.card Roots : ℝ) ^ 2) := by positivity
  have h := S.reference_improvement L hm hlarge hL
  linarith only [h, hgain]

/-- The reference lower bound passes to any actual macro maximizer on the
joint probability simplex. -/
theorem reference_lower_le_jointPhi_maximizer (S : ScalarData Roots Kinds Modules)
    (L : ℕ) (p : Roots ⊕ Kinds → ℝ)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hmax : ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' →
      S.jointPhi p' ≤ S.jointPhi p) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) -
      (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) /
        (Fintype.card Roots : ℝ) ^ 3 ≤ S.jointPhi p := by
  apply (S.reference_lower L hq hmq hL).trans
  exact hmax S.referenceWeights (S.reference_probabilityWeights hq hmq)

theorem reference_improvement_le_jointPhi_maximizer (S : ScalarData Roots Kinds Modules)
    (L : ℕ) (p : Roots ⊕ Kinds → ℝ) (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hmax : ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' →
      S.jointPhi p' ≤ S.jointPhi p) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (16 * (Fintype.card Roots : ℝ) ^ 2) ≤ S.jointPhi p := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  have hq : 0 < Fintype.card Roots := lt_of_lt_of_le hm hmq
  apply (S.reference_improvement L hm hlarge hL).trans
  exact hmax S.referenceWeights (S.reference_probabilityWeights hq hmq)

theorem coeffA_lt_jointPhi_maximizer (S : ScalarData Roots Kinds Modules)
    (L : ℕ) (p : Roots ⊕ Kinds → ℝ) (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hmax : ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' →
      S.jointPhi p' ≤ S.jointPhi p) : coeffA (Fintype.card Roots) < S.jointPhi p := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  have hq : 0 < Fintype.card Roots := lt_of_lt_of_le hm hmq
  apply (S.coeffA_lt_reference L hm hlarge hL).trans_le
  exact hmax S.referenceWeights (S.reference_probabilityWeights hq hmq)

end ScalarData

end TuranUniversality.StructuralThree
