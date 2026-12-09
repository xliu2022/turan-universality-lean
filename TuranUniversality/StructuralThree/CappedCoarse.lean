module

public import TuranUniversality.StructuralThree.AmbiguityEnvelope
public import TuranUniversality.StructuralThree.CorrectionBounds
public import TuranUniversality.StructuralThree.LocalizationBootstrap

@[expose] public section

/-! # The coarse estimate also holds for the capped scalar relaxation

The actual finite module corrections satisfy a universal one-root budget.
Together with the single-code side of the ambiguity cap, this proves the
coarse estimate without assuming the refined small-variance regime.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

theorem cappedScore_le_coarse (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.cappedScore z y w Q ε ≤
      coeffA (Fintype.card Roots) + (typeMass y + w) / (2 * (Fintype.card Roots : ℝ)) +
      (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) - ε * (typeMass y + w) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z := by
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hbound := S.cappedPhi_le_single_code z y w hq hz hy hw
  have htype := S.type_main_add_correction_le z y hz hy
  have hcubic :
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 +
        coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (typeMass y + w) +
        rootMass z * (typeMass y + w) ^ 2 / 2 +
        (1 / 6 - ε) * (typeMass y + w) ^ 3 -
        rootMass z / 12 * rootVariance Finset.univ z ≤
      coeffA (Fintype.card Roots) + (typeMass y + w) / (2 * (Fintype.card Roots : ℝ)) +
        (typeMass y + w) ^ 2 / (Fintype.card Roots : ℝ) - ε * (typeMass y + w) ^ 3 -
        rootMass z / 12 * rootVariance Finset.univ z := by
    rw [CoarseEnvelope.cubic_expansion _ _ _ ε _ (ne_of_gt hqpos) hmass]
    exact CoarseEnvelope.expanded_le_relaxed _ _ _ ε _
      (by exact_mod_cast (show 2 ≤ Fintype.card Roots by omega)) (add_nonneg hv hw)
  unfold cappedScore
  ring_nf at hbound htype hcubic ⊢
  linarith only [hbound, htype, hcubic, hQ]

/-- Any score dominated by the actual cap inherits the first mass estimate. -/
theorem dataMass_sq_le_of_cappedScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hscore : coeffA (Fintype.card Roots) ≤ P)
    (hP : P ≤ S.cappedScore z y w Q ε) :
    (typeMass y + w) ^ 2 ≤ 3 / (2 * ε * (Fintype.card Roots : ℝ)) := by
  apply LocalizationBootstrap.coarse_mass_sq_bound
    (Fintype.card Roots) ε (rootMass z) (typeMass y + w)
    (rootVariance Finset.univ z) (coeffA (Fintype.card Roots)) P
  · exact_mod_cast (show 0 < Fintype.card Roots by omega)
  · exact hε
  · exact Finset.sum_nonneg fun r _ => hz r
  · exact add_nonneg (Finset.sum_nonneg fun A _ => hy A) hw
  · exact rootVariance_univ_nonneg z
  · exact hmass
  · exact hscore
  · exact hP.trans (S.cappedScore_le_coarse z y w Q ε hq hz hy hw hQ hmass)

end TuranUniversality.StructuralThree.ScalarData
