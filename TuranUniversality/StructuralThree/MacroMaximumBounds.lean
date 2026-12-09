module

public import TuranUniversality.StructuralThree.FineLocalization

@[expose] public section

/-! # Explicit value bounds for the attained macro maximum

The completed-square estimate first bounds any score below the actual capped
polynomial. Fine localization then gives the cubic-order error term. Applying
this to the chosen maximizing probability weights proves both sides of the
value estimate, without using uniqueness or a curvature hypothesis.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- Dropping the nonnegative completed-square costs bounds the actual capped
score by the reference main term and a quadratic mass error. -/
theorem score_le_reference_add_quadratic_of_cappedScore
    (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P : ℝ) (L : ℕ)
    (hq : 8 ≤ Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hscore : coeffA (Fintype.card Roots) ≤ P)
    (hP : P ≤ S.cappedScore z y w Q ε) :
    P ≤ coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) +
      (2 + (Fintype.card Modules : ℝ) * L) * (typeMass y + w) ^ 2 /
        (Fintype.card Roots : ℝ) := by
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hmpos : (0 : ℝ) < Fintype.card Kinds := by exact_mod_cast hm
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hs : rootMass z ≤ 1 := by linarith
  have hC : 0 ≤ (Fintype.card Modules : ℝ) * L := by positivity
  have hcoarse := S.dataMass_sq_le_of_cappedScore z y w Q ε P hq hz hy hw hQ hmass hε hscore hP
  have hsmall := LocalizationBootstrap.smallness_of_coarse (Fintype.card Roots) ε
    ((Fintype.card Modules : ℝ) * L) (typeMass y + w) hqpos hε hcoarse hsize hquartic
  have hE : S.correction z y ≤
      ((Fintype.card Modules : ℝ) * L) * (typeMass y) ^ 2 / (Fintype.card Roots : ℝ) +
        rootVariance Finset.univ z / 64 +
        16 * ((Fintype.card Modules : ℝ) * L) ^ 2 * (typeMass y) ^ 4 := by
    have h := (le_abs_self (S.correction z y)).trans
      (S.abs_correction_le_young z y L (1 / 64) hz hy hL hs (by norm_num))
    convert h using 1
    ring
  have hrefined : P ≤
      coeffA (Fintype.card Roots) + typeMass y / (2 * (Fintype.card Roots : ℝ)) +
      2 * (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) - ε * (typeMass y + w) ^ 3 -
      rootMass z * (typeMass y) ^ 2 / (2 * (Fintype.card Kinds : ℝ)) -
      rootMass z * rootVariance Finset.univ y / 2 -
      (rootMass z / 12 - w / 2) * rootVariance Finset.univ z + S.correction z y - Q := by
    convert hP.trans (S.cappedScore_le_refined z y w Q ε hq hm hz hy hw hmass) using 1
    ring
  have hcomplete := LocalizationArithmetic.complete_square_bound
    (Fintype.card Roots) (Fintype.card Kinds) ε ((Fintype.card Modules : ℝ) * L)
    (rootMass z) (typeMass y) w (typeMass y + w)
    (rootVariance Finset.univ z) (rootVariance Finset.univ y) Q (S.correction z y)
    P (coeffA (Fintype.card Roots)) hqpos hmpos hC hv hw
    (rootVariance_univ_nonneg z) (rootVariance_univ_nonneg y)
    rfl hmass hsmall.1 hεm hsmall.2 hE hrefined
  change localizationError z y Q + ε * (typeMass y + w) ^ 3 / 2 ≤ _ at hcomplete
  have herror := localizationError_nonneg z y Q hQ
  have hreward : 0 ≤ ε * (typeMass y + w) ^ 3 / 2 := by positivity
  linarith only [hcomplete, herror, hreward]

/-- A score in the actual reference-height strip has the same explicit
cubic-order upper value bound as the macro maximum. -/
theorem score_le_reference_add_localizationBudget
    (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hP : P ≤ S.cappedScore z y w Q ε)
    (hnear : S.phi S.referenceRoots S.referenceTypes - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P) :
    P ≤ coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) +
      S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 8 ≤ Fintype.card Roots := by omega
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hquad := S.score_le_reference_add_quadratic_of_cappedScore z y w Q ε P L
    hq hm hz hy hw hQ hmass hε hεm hL hsize hquartic
    (S.coeffA_le_of_near_reference L P hm hlarge hL hnear) hP
  have hfine := S.fine_localization_near_reference z y w Q ε P L
    hm hz hy hw hQ hmass hε hεm hL hlarge hsize hquartic hP hnear
  have ht : 0 ≤ typeMass y + w := add_nonneg (Finset.sum_nonneg fun A _ => hy A) hw
  have hsquare : (typeMass y + w) ^ 2 ≤
      (S.localizationRadius L ε / (Fintype.card Roots : ℝ)) ^ 2 :=
    (sq_le_sq₀ ht (ht.trans hfine.1)).mpr hfine.1
  have hscaled := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ (2 + (Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) by positivity)
  have hidentity : (2 + (Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) *
      (S.localizationRadius L ε / (Fintype.card Roots : ℝ)) ^ 2 =
      ((2 + (Fintype.card Modules : ℝ) * L) * (S.localizationRadius L ε) ^ 2) /
        (Fintype.card Roots : ℝ) ^ 3 := by ring
  rw [hidentity] at hscaled
  have hbudget : (2 + (Fintype.card Modules : ℝ) * L) * (S.localizationRadius L ε) ^ 2 ≤
      S.localizationBudget L ε := by
    unfold localizationBudget LocalizationBootstrap.budget localizationRadius
    have hC : (0 : ℝ) ≤ referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L :=
      Nat.cast_nonneg _
    linarith
  have hdiv := div_le_div_of_nonneg_right hbudget (pow_nonneg hqpos.le 3)
  have hquadratic :
      (2 + (Fintype.card Modules : ℝ) * L) * (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) ≤
        S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
    calc
      _ = (2 + (Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) *
          (typeMass y + w) ^ 2 := by ring
      _ ≤ _ := hscaled.trans hdiv
  linarith only [hquad, hquadratic]

variable [Nonempty (Roots ⊕ Kinds)]

/-- The actual attained maximum has a two-sided explicit cubic-order error
around the reference main term. No uniqueness assumption is used. -/
theorem macroMaximum_abs_reference_le (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε) (hεupper : ε ≤ 1 / 6)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ)) :
    |S.macroMaximum - (coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2))| ≤
      S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  let z : Roots → ℝ := fun r => S.maximumWeights (.inl r)
  let y : Kinds → ℝ := fun A => S.maximumWeights (.inr A)
  have hp := S.maximumWeights_probability
  have hmass : rootMass z + (typeMass y + 0) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type, add_zero] using hp.2
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  have hcap : S.macroMaximum ≤ S.cappedScore z y 0 0 ε :=
    S.phi_le_cappedScore_zero z y ε (fun A => hp.1 _) hεupper
  have hnear : S.phi S.referenceRoots S.referenceTypes - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      S.macroMaximum :=
    (sub_le_self _ (by positivity)).trans (S.reference_le_macroMaximum hq hmq)
  have hupper := S.score_le_reference_add_localizationBudget z y 0 0 ε S.macroMaximum L
    hm (fun r => hp.1 _) (fun A => hp.1 _) (by norm_num) (by norm_num) hmass
    hε hεm hL hlarge hsize hquartic hcap hnear
  have hlower := S.macroMaximum_reference_lower L hq hmq hL
  have hbudget : (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) ≤
      S.localizationBudget L ε := by
    unfold localizationBudget LocalizationBootstrap.budget
    have hnonneg : 0 ≤ (2 + (Fintype.card Modules : ℝ) * L) *
        (LocalizationBootstrap.radius ε
          ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1)
          (2 + (Fintype.card Modules : ℝ) * L)) ^ 2 := by positivity
    linarith
  have hdiv := div_le_div_of_nonneg_right hbudget
    (show (0 : ℝ) ≤ (Fintype.card Roots : ℝ) ^ 3 by positivity)
  apply abs_le.mpr
  constructor <;> linarith only [hlower, hupper, hdiv]

/-- The attained value already gives a density strictly above three quarters
under the reference threshold alone. Fine localization is not needed here. -/
theorem three_quarters_lt_six_macroMaximum (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots) : (3 : ℝ) / 4 < 6 * S.macroMaximum := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq16 : (16 : ℝ) ≤ Fintype.card Roots := by
    exact_mod_cast (show 16 ≤ Fintype.card Roots by omega)
  have hqpos : (0 : ℝ) < Fintype.card Roots := by linarith
  have hqzero := ne_of_gt hqpos
  have hidentity : 6 * coeffA (Fintype.card Roots) =
      ((Fintype.card Roots : ℝ) - 1) * ((Fintype.card Roots : ℝ) - 2) /
        (Fintype.card Roots : ℝ) ^ 2 := by
    unfold coeffA
    field_simp
  have hbaseline : (3 : ℝ) / 4 < 6 * coeffA (Fintype.card Roots) := by
    rw [hidentity]
    apply (lt_div_iff₀ (sq_pos_of_pos hqpos)).mpr
    have hproduct := mul_nonneg (sub_nonneg.mpr hq16) hqpos.le
    nlinarith only [hproduct, hq16]
  have hstrict := S.coeffA_lt_macroMaximum L hm hlarge hL
  linarith only [hbaseline, hstrict]

end TuranUniversality.StructuralThree.ScalarData
