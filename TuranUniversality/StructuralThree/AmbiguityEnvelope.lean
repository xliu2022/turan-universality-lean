module

public import TuranUniversality.StructuralThree.CoarseEnvelope

@[expose] public section

/-! # The capped scalar envelope for actual ambiguous codes

Each ambiguous coefficient is the weight of an actual intersection of allowed
root-pair links. Its two proved bounds give the cap used in V5. The stronger
envelope retains the declared-type variance and the ambiguity penalty.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w a

theorem type_pairs_variance_identity {Kinds : Type v} [Fintype Kinds] [DecidableEq Kinds]
    (y : Kinds → ℝ) (hm : 0 < Fintype.card Kinds) :
    elementary Finset.univ y 2 =
      ((typeMass y) ^ 2 - (typeMass y) ^ 2 / (Fintype.card Kinds : ℝ) -
        rootVariance Finset.univ y) / 2 := by
  have h₂ := elementary_second_identity (Finset.univ : Finset Kinds) y
  have hV := ScalarData.root_second_moment y hm
  change (∑ A, (y A) ^ 2) = rootVariance Finset.univ y +
    (typeMass y) ^ 2 / (Fintype.card Kinds : ℝ) at hV
  change 2 * elementary Finset.univ y 2 = (typeMass y) ^ 2 - ∑ A, (y A) ^ 2 at h₂
  linarith

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- Diffuse ambiguous contribution using the actual common code coefficients. -/
noncomputable def ambiguousPhi {Amb : Type a} [Fintype Amb]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (y : Kinds → ℝ)
    (I : Amb → Finset Kinds) (x : Amb → ℝ) : ℝ :=
  S.phi z y + (∑ d, commonCodeCoefficient S.codes z (I d) * x d) +
    rootMass z * (typeMass y * (∑ d, x d) + (∑ d, x d) ^ 2 / 2)

/-- The cap uses both the single-code and the stronger ambiguous-code bound. -/
noncomputable def cappedPhi (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w : ℝ) : ℝ :=
  S.phi z y + ambiguityCap z * w + rootMass z * (typeMass y * w + w ^ 2 / 2)

/-- The capped relaxation with an explicit physical loss and a cubic reward bound. -/
noncomputable def cappedScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε : ℝ) : ℝ :=
  S.cappedPhi z y w - Q + (1 / 6 - ε) * (typeMass y + w) ^ 3

theorem ambiguousPhi_le_cappedPhi {Amb : Type a} [Fintype Amb]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (y : Kinds → ℝ)
    (I : Amb → Finset Kinds) (x : Amb → ℝ)
    (hq : 0 < Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hx : ∀ d, 0 ≤ x d) (hI : ∀ d, 2 ≤ (I d).card) :
    S.ambiguousPhi z y I x ≤ S.cappedPhi z y (∑ d, x d) := by
  have hsum : (∑ d, commonCodeCoefficient S.codes z (I d) * x d) ≤
      ambiguityCap z * (∑ d, x d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
      (commonCodeCoefficient_le_cap S.codes z (I d) hq hz (hI d)) (hx d)
  unfold ambiguousPhi cappedPhi
  linarith

omit [Fintype Modules] [DecidableEq Modules] in
theorem full_code_sum_bound (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hq : 0 < Fintype.card Roots)
    (hy : ∀ A, 0 ≤ y A) :
    (∑ A, codeCoefficient S.codes z A * y A) ≤
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * typeMass y := by
  unfold typeMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right
    (codeCoefficient_le S.codes z A hq) (hy A)

theorem cappedPhi_le_single_code (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) :
    S.cappedPhi z y w ≤
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 +
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (typeMass y + w) +
      rootMass z * (elementary Finset.univ y 2 + typeMass y * w + w ^ 2 / 2) +
      S.correction z y - rootMass z / 12 * rootVariance Finset.univ z := by
  have h₃ := root_triples_bound z hq hz
  have h₂ := S.full_code_sum_bound z y (by omega) hy
  have hcap := mul_le_mul_of_nonneg_right
    (min_le_left (coeffB (Fintype.card Roots) * (rootMass z) ^ 2)
      (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
        rootVariance Finset.univ z / 2)) hw
  change ambiguityCap z * w ≤ coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * w at hcap
  unfold cappedPhi phi
  nlinarith

/-- Preserve the ambiguity penalty and the variance of the declared type masses. -/
theorem cappedPhi_le_strong_code (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) :
    S.cappedPhi z y w ≤
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 +
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (typeMass y + w) +
      rootMass z * (typeMass y + w) ^ 2 / 2 -
      rootMass z / (2 * (Fintype.card Kinds : ℝ)) * (typeMass y) ^ 2 -
      rootMass z / 2 * rootVariance Finset.univ y -
      (rootMass z / 12 - w / 2) * rootVariance Finset.univ z -
      (rootMass z) ^ 2 * w / (2 * (Fintype.card Roots : ℝ)) + S.correction z y := by
  have h₃ := root_triples_bound z hq hz
  have h₂ := S.full_code_sum_bound z y (by omega) hy
  have hcap := mul_le_mul_of_nonneg_right
    (min_le_right (coeffB (Fintype.card Roots) * (rootMass z) ^ 2)
      (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
        rootVariance Finset.univ z / 2)) hw
  change ambiguityCap z * w ≤
    (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
      rootVariance Finset.univ z / 2) * w at hcap
  have hcoef : ((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) =
      coeffB (Fintype.card Roots) - 1 / (2 * Fintype.card Roots) := by
    unfold coeffB
    ring
  rw [hcoef] at hcap
  unfold cappedPhi phi
  calc
    _ ≤ (coeffA (Fintype.card Roots) * (rootMass z) ^ 3 -
        rootMass z / 12 * rootVariance Finset.univ z) +
        coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * typeMass y +
        rootMass z * elementary Finset.univ y 2 + S.correction z y +
        ((coeffB (Fintype.card Roots) - 1 / (2 * Fintype.card Roots)) *
          (rootMass z) ^ 2 + rootVariance Finset.univ z / 2) * w +
        rootMass z * (typeMass y * w + w ^ 2 / 2) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₃ h₂) le_rfl)
        le_rfl) hcap) le_rfl
    _ = _ := by rw [type_pairs_variance_identity y hm]; ring

/-- Combine the total-mass linear term with the actual ambiguity penalty. -/
theorem ambiguity_linear_bound (q s v w : ℝ) (hq : 0 < q)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hmass : s + (v + w) = 1) :
    (v + w) / (2 * q) - s ^ 2 * w / (2 * q) ≤
      v / (2 * q) + (v + w) ^ 2 / q := by
  have hs : s = 1 - (v + w) := by linarith
  have hnum : 0 ≤ (v + w) * (2 * v + (v + w) * w) := by positivity
  have hdiff : (v / (2 * q) + (v + w) ^ 2 / q) -
      ((v + w) / (2 * q) - s ^ 2 * w / (2 * q)) =
      (v + w) * (2 * v + (v + w) * w) / (2 * q) := by
    rw [hs]
    ring
  have hnonneg := div_nonneg hnum (show 0 ≤ 2 * q by positivity)
  rw [← hdiff] at hnonneg
  linarith

/-- The refined envelope in the localization argument, before absorbing the
actual module correction. The declared-type and root variances are retained. -/
theorem cappedScore_le_refined (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.cappedScore z y w Q ε ≤
      coeffA (Fintype.card Roots) + typeMass y / (2 * (Fintype.card Roots : ℝ)) +
      2 * (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) -
      ε * (typeMass y + w) ^ 3 -
      rootMass z / (2 * (Fintype.card Kinds : ℝ)) * (typeMass y) ^ 2 -
      rootMass z / 2 * rootVariance Finset.univ y -
      (rootMass z / 12 - w / 2) * rootVariance Finset.univ z + S.correction z y - Q := by
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hbound := S.cappedPhi_le_strong_code z y w hq hm hz hy hw
  have hcubic :
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 +
        coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (typeMass y + w) +
        rootMass z * (typeMass y + w) ^ 2 / 2 +
        (1 / 6 - ε) * (typeMass y + w) ^ 3 -
        rootMass z / 12 * rootVariance Finset.univ z ≤
      coeffA (Fintype.card Roots) + (typeMass y + w) / (2 * (Fintype.card Roots : ℝ)) +
        (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) -
        ε * (typeMass y + w) ^ 3 - rootMass z / 12 * rootVariance Finset.univ z := by
    rw [CoarseEnvelope.cubic_expansion _ _ _ ε _ (ne_of_gt hqpos) hmass]
    exact CoarseEnvelope.expanded_le_relaxed _ _ _ ε _
      (by exact_mod_cast (show 2 ≤ Fintype.card Roots by omega)) (add_nonneg hv hw)
  have hlinear := ambiguity_linear_bound (Fintype.card Roots) (rootMass z)
    (typeMass y) w hqpos hv hw hmass
  unfold cappedScore
  ring_nf at hbound hcubic hlinear ⊢
  linarith only [hbound, hcubic, hlinear]

end ScalarData

end TuranUniversality.StructuralThree
