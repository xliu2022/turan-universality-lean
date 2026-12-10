module

public import TuranUniversality.StructuralThree.ClockedSamplingMargins

@[expose] public section

/-! # A carrier-independent tolerance for both original class errors

The explicit P3 bound and the original endpoint/exterior nonneighbor
bound make both errors small at the unchanged original weights.  The
same tolerance retains the actual inner and exterior mass margins.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingThresholds

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def tolerance (p : Parameters) (β : BinaryWord) (F ε : ℝ) : ℝ :=
  min (ClockedSamplingMargins.tolerance p F)
    (min (ε * ClockedZeroTriples.rootFloor p * (ε / 8)^2 / 24)
      (ε * (2 * ClockedCompletedUpper.innerCoefficient β * ClockedInnerLimits.massFloor p β F) / 8))

theorem tolerance_pos (p : Parameters) (β : BinaryWord) (F ε : ℝ)
    (hF : p.scalar.macroMaximum < F) (hε : 0 < ε) : 0 < tolerance p β F ε := by
  have hr := ClockedZeroTriples.rootFloor_pos p
  have hm := ClockedInnerLimits.massFloor_pos p β F hF
  have hk := ClockedCompletedUpper.innerCoefficient_pos β
  unfold tolerance
  exact lt_min (ClockedSamplingMargins.tolerance_pos p F hF) (lt_min (by positivity) (by positivity))

theorem tolerance_le_margins (p : Parameters) (β : BinaryWord) (F ε : ℝ) :
    tolerance p β F ε ≤ ClockedSamplingMargins.tolerance p F := min_le_left _ _

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)

include hF hbound hH hx in
theorem errors_le (ε : ℝ) (hε : 0 < ε)
    (hnear : F - tolerance p β F ε ≤ H.edgePolynomial x) :
    ClockedJoinedClassErrors.withinLoss p H x ≤ ε ∧
      ClockedJoinedClassErrors.crossLoss p H x ≤ ε := by
  have hm : F - ClockedSamplingMargins.tolerance p F ≤ H.edgePolynomial x :=
    (sub_le_sub_left (tolerance_le_margins p β F ε) F).trans hnear
  have hroot : F - ClockedUnifiedRawMargins.tolerance p ≤ H.edgePolynomial x :=
    (sub_le_sub_left (min_le_left _ _) F).trans hm
  have hinner : F - (F - p.scalar.macroMaximum) / 2 ≤ H.edgePolynomial x :=
    (sub_le_sub_left (min_le_right _ _) F).trans hm
  have hD₁ : F - H.edgePolynomial x ≤
      ε * ClockedZeroTriples.rootFloor p * (ε / 8)^2 / 24 := by
    have ht : tolerance p β F ε ≤ ε * ClockedZeroTriples.rootFloor p * (ε / 8)^2 / 24 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hD₂ : F - H.edgePolynomial x ≤
      ε * (2 * ClockedCompletedUpper.innerCoefficient β * ClockedInnerLimits.massFloor p β F) / 8 := by
    have ht : tolerance p β F ε ≤
        ε * (2 * ClockedCompletedUpper.innerCoefficient β * ClockedInnerLimits.massFloor p β F) / 8 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hr := ClockedZeroTriples.rootFloor_pos p
  have heps : 0 < ε / 8 := by positivity
  have hterm : 3 * (2 * (F - H.edgePolynomial x) / ClockedZeroTriples.rootFloor p) / (ε / 8)^2 ≤ ε / 4 := by
    have heq : 3 * (2 * (F - H.edgePolynomial x) / ClockedZeroTriples.rootFloor p) / (ε / 8)^2 =
        6 * (F - H.edgePolynomial x) / (ClockedZeroTriples.rootFloor p * (ε / 8)^2) := by ring
    rw [heq]
    apply (div_le_iff₀ (mul_pos hr (sq_pos_of_pos heps))).mpr
    nlinarith
  have he := ClockedExteriorClusters.error_le_deficit p β F hF.le hbound H hH x hx hroot (ε / 8) heps
  have he' : ActualExteriorClusters.error H x ≤ ε / 2 := by linarith
  have hn := (ClockedInnerLimits.deficit_at_floor p β F hF hbound H hH x hx hinner).2
  have hden : 0 < 2 * ClockedCompletedUpper.innerCoefficient β * ClockedInnerLimits.massFloor p β F :=
    mul_pos (mul_pos (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β))
      (ClockedInnerLimits.massFloor_pos p β F hF)
  have hnd : (F - H.edgePolynomial x) /
      (2 * ClockedCompletedUpper.innerCoefficient β * ClockedInnerLimits.massFloor p β F) ≤ ε / 8 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hw := ClockedJoinedClassErrors.withinLoss_le p β H hH x hx
  have hc := ClockedJoinedClassErrors.crossLoss_le p H x hx
  constructor <;> linarith

end TuranUniversality.StructuralThree.ClockedSamplingThresholds
