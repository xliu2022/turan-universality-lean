module

public import TuranUniversality.StructuralThree.CappedCoarse
public import TuranUniversality.StructuralThree.LocalizationArithmetic
public import TuranUniversality.StructuralThree.ReferenceTrial

@[expose] public section

/-! # Effective fine localization of the actual capped polynomial

The reference score, actual finite module correction, both sides of the code
cap, and the scalar bootstrap are combined here. All size thresholds and
constants are explicit. No localization conclusion is assumed as data.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The joint error appearing in the completed-square localization estimate. -/
noncomputable def localizationError (z : Roots → ℝ) (y : Kinds → ℝ) (Q : ℝ) : ℝ :=
  (typeMass y - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 /
      (2 * (Fintype.card Kinds : ℝ)) +
    (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q

theorem localizationError_nonneg (z : Roots → ℝ) (y : Kinds → ℝ) (Q : ℝ)
    (hQ : 0 ≤ Q) : 0 ≤ localizationError z y Q := by
  unfold localizationError
  have hz := rootVariance_univ_nonneg z
  have hy := rootVariance_univ_nonneg y
  positivity

namespace ScalarData

/-- Explicit fine bounds from a reference-height strip and the actual capped
score. The parameter C₀ measures the strip's reference error. -/
theorem fine_localization_of_cappedScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P C₀ : ℝ) (L : ℕ)
    (hq : 8 ≤ Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ)) (h₀ : 0 ≤ C₀)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hscore : coeffA (Fintype.card Roots) ≤ P)
    (hP : P ≤ S.cappedScore z y w Q ε)
    (hnear : coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) - P ≤
        C₀ / (Fintype.card Roots : ℝ) ^ 3) :
    typeMass y + w ≤ LocalizationBootstrap.radius ε C₀
        (2 + (Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) ∧
    localizationError z y Q ≤ LocalizationBootstrap.budget ε C₀
        (2 + (Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) ^ 3 := by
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
  have hcost : localizationError z y Q + ε * (typeMass y + w) ^ 3 / 2 ≤
      C₀ / (Fintype.card Roots : ℝ) ^ 3 +
        (2 + (Fintype.card Modules : ℝ) * L) * (typeMass y + w) ^ 2 /
          (Fintype.card Roots : ℝ) := by linarith
  exact LocalizationBootstrap.mass_and_error_bound (Fintype.card Roots) ε C₀
    (2 + (Fintype.card Modules : ℝ) * L) (typeMass y + w) (localizationError z y Q)
    hqpos hε h₀ (by positivity) (add_nonneg hv hw) (localizationError_nonneg z y Q hQ) hcost

/-- The constants depend only on the fixed type/module counts, module length,
and the inner-density gap, rather than on the number of roots. -/
noncomputable def localizationRadius (_S : ScalarData Roots Kinds Modules) (L : ℕ) (ε : ℝ) : ℝ :=
  LocalizationBootstrap.radius ε
    ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1)
    (2 + (Fintype.card Modules : ℝ) * L)

noncomputable def localizationBudget (_S : ScalarData Roots Kinds Modules) (L : ℕ) (ε : ℝ) : ℝ :=
  LocalizationBootstrap.budget ε
    ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1)
    (2 + (Fintype.card Modules : ℝ) * L)

/-- Every score within q⁻³ below the real reference trial already exceeds
the root-only baseline, at the stated explicit threshold. -/
theorem coeffA_le_of_near_reference (S : ScalarData Roots Kinds Modules) (L : ℕ) (P : ℝ)
    (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hnear : S.phi S.referenceRoots S.referenceTypes - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P) :
    coeffA (Fintype.card Roots) ≤ P := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq16 : 16 ≤ Fintype.card Roots := by omega
  have hqpos : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hm1 : (1 : ℝ) ≤ Fintype.card Kinds := by exact_mod_cast hm
  have hq16' : (16 : ℝ) ≤ Fintype.card Roots := by exact_mod_cast hq16
  have hmq : (16 : ℝ) ≤ (Fintype.card Kinds : ℝ) * (Fintype.card Roots : ℝ) := by nlinarith
  have hgain : 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      (Fintype.card Kinds : ℝ) / (16 * (Fintype.card Roots : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hmq (sq_nonneg (Fintype.card Roots : ℝ))]
  have href := S.reference_improvement L hm hlarge hL
  linarith

/-- Fine localization in the q⁻³ strip below the actual reference score.
In particular this applies to the strip below any actual macro maximum. -/
theorem fine_localization_near_reference (S : ScalarData Roots Kinds Modules)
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
    typeMass y + w ≤ S.localizationRadius L ε / (Fintype.card Roots : ℝ) ∧
    localizationError z y Q ≤ S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 8 ≤ Fintype.card Roots := by omega
  have hqpos : 0 < Fintype.card Roots := by omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  have href := S.reference_lower L hqpos hmq hL
  have hstrip : coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) - P ≤
      ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1) /
        (Fintype.card Roots : ℝ) ^ 3 := by
    ring_nf at href hnear ⊢
    linarith
  exact S.fine_localization_of_cappedScore z y w Q ε P
    ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1) L
    hq hm hz hy hw hQ hmass hε hεm (by positivity) hL hsize hquartic
    (S.coeffA_le_of_near_reference L P hm hlarge hL hnear) hP hstrip

end ScalarData

end TuranUniversality.StructuralThree
