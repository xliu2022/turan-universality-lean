module

public import TuranUniversality.StructuralThree.ClockedSamplingExpectation
public import TuranUniversality.StructuralThree.ClockedJoinedClassErrors

@[expose] public section

/-! # High-score probability for the actual independently sampled classes

The class map is the proved zero-shadow clustering of the original input.
The loss bound uses only its actual discrepancy, the original score deficit,
and the number of independent residual samples.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingGoodProbability

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
  (S : Finset (Option Data)) (N : ℕ)

local notation "c" => ActualExteriorClusters.fullClass H x
local notation "F" => ClockedClosedCore.densityScore p β

include hH hx in
theorem expected_score_ge (hN : 0 < N) (a₀ : Data) :
    H.edgePolynomial x - (1 / 2 : ℝ) * ActualExteriorClusters.error H x - (1 / 2 : ℝ) / N ≤
      (distribution p H x c S N hx a₀).expect (score p H x c S N) := by
  have hl := ClockedSamplingExpectation.expected_score_ge_original p H x c S N β hH hx hN a₀
  change H.edgePolynomial x - ClockedJoinedClassErrors.withinLoss p H x - (1 / 2 : ℝ) / N ≤ _ at hl
  have hw := ClockedJoinedClassErrors.withinLoss_le p β H hH x hx
  linarith

include hH hx in
theorem expected_deficit_le (hN : 0 < N) (a₀ : Data) :
    F - (distribution p H x c S N hx a₀).expect (score p H x c S N) ≤
      F - H.edgePolynomial x + (1 / 2 : ℝ) * ActualExteriorClusters.error H x + (1 / 2 : ℝ) / N := by
  have h := expected_score_ge p β H hH x hx S N hN a₀
  linarith

include hH hx in
theorem score_badMass_le (A : History p β) (ha : 0 < payloadMass p H x)
    (hN : 0 < N) (hS : none ∈ S) (a₀ : Data) (δ : ℝ) (hδ : 0 < δ) :
    (distribution p H x c S N hx a₀).badMass (score p H x c S N) F δ ≤
      (F - H.edgePolynomial x + (1 / 2 : ℝ) * ActualExteriorClusters.error H x + (1 / 2 : ℝ) / N) / δ := by
  have hupper : (distribution p H x c S N hx a₀).All (fun ω => score p H x c S N ω ≤ F) :=
    (all_supported p H x c S N hx a₀).imp (fun ω hω =>
      score_le_density p H x c S N β hH A hx ha hN hS a₀ ω hω)
  have hlow := expected_score_ge p β H hH x hx S N hN a₀
  have h := FiniteLaw.badMass_le_deficit (distribution p H x c S N hx a₀)
    (score p H x c S N)
    (H.edgePolynomial x - (1 / 2 : ℝ) * ActualExteriorClusters.error H x - (1 / 2 : ℝ) / N)
    F F δ hδ le_rfl hupper hlow
  convert h using 1
  ring

end TuranUniversality.StructuralThree.ClockedSamplingGoodProbability
