module

public import TuranUniversality.StructuralThree.ActualJoinedClasses
public import TuranUniversality.StructuralThree.ClockedNormalizedShadow
public import TuranUniversality.StructuralThree.ClockedExteriorClusters
public import TuranUniversality.StructuralThree.ClockedInnerLimits
public import TuranUniversality.StructuralThree.ClockedHaltingLosses

@[expose] public section

/-! # Both actual errors of the full payload/exterior partition vanish -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedJoinedClassErrors

open scoped BigOperators Classical Topology
open Filter TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedGraphSplit ClassRepresentativeSampling ActualJoinedClasses

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u v
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)

def withinLoss : ℝ := withinQuadratic (ActualJoinedClasses.classOf H x)
  (ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)))
  (fun a => x (.inr a))

def crossLoss : ℝ := JoinedClassPartition.crossError
  (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H)) (ActualJoinedClasses.classOf H x)
  (fun a => x (.inr a))

include hx in
theorem withinLoss_nonneg : 0 ≤ withinLoss p H x := by
  unfold withinLoss withinQuadratic
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact mul_nonneg (mul_nonneg (hx.1 (.inr a))
      (ClockedNormalizedShadow.kernel_nonneg p H x hx a b)) (hx.1 (.inr b))
  · exact le_rfl

include hH hx in
theorem withinLoss_le : withinLoss p H x ≤ (1 / 2 : ℝ) * ActualExteriorClusters.error H x :=
  ActualJoinedClasses.withinQuadratic_le H x hx.1 _
    (ClockedNormalizedShadow.kernel_le_shadow p H x hx)
    (ClockedNormalizedShadow.kernel_endpoint_zero p H β hH _)

include hx in
theorem crossLoss_nonneg : 0 ≤ crossLoss p H x := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact mul_nonneg (hx.1 (.inr a)) (hx.1 (.inr b))
  · exact le_rfl

include hx in
theorem crossLoss_le : crossLoss p H x ≤ ActualExteriorClusters.error H x +
    2 * ProtectedActiveNonneighbors.weightedNonadjacency (outer H) RootedRandomReduction.dataVertices
      ((endpointData H).image Sum.inr) x := by
  have he : crossLoss p H x = JoinedClassPartition.crossError (RootShadow.Adjacent H)
      (ActualJoinedClasses.classOf H x) (fun a => x (.inr a)) := by
    unfold crossLoss JoinedClassPartition.crossError
    simp only [ClockedNormalizedShadow.shadow_iff]
  rw [he, ← ActualJoinedClasses.boundaryError_eq_original H x]
  exact ActualJoinedClasses.crossError_le H x hx.1

variable {Index : Type v} {D : Index → Type u}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  (graphs : ∀ i, RGraph (p.Roots ⊕ D i) 3)
  (hgraphs : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (graphs i))
  (w : ∀ i, p.Roots ⊕ D i → ℝ) (hw : ∀ i, ProbabilityWeights (w i))

include hgraphs hw in
theorem withinLoss_tendsto_zero (A : History p β) (l : Filter Index)
    (hs : Tendsto (fun i => (graphs i).edgePolynomial (w i)) l (𝓝 (ClockedClosedCore.densityScore p β))) :
    Tendsto (fun i => withinLoss p (graphs i) (w i)) l (𝓝 0) := by
  have he := ClockedExteriorClusters.error_tendsto_zero_at_density p β graphs hgraphs w hw A l hs
  have hb : Tendsto (fun i => (1 / 2 : ℝ) * ActualExteriorClusters.error (graphs i) (w i)) l (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (1 / 2 : ℝ)
  exact squeeze_zero (fun i => withinLoss_nonneg p (graphs i) (w i) (hw i))
    (fun i => withinLoss_le p β (graphs i) (hgraphs i) (w i) (hw i)) hb

include hgraphs hw in
theorem crossLoss_tendsto_zero (A : History p β) (l : Filter Index)
    (hs : Tendsto (fun i => (graphs i).edgePolynomial (w i)) l (𝓝 (ClockedClosedCore.densityScore p β))) :
    Tendsto (fun i => crossLoss p (graphs i) (w i)) l (𝓝 0) := by
  have he := ClockedExteriorClusters.error_tendsto_zero_at_density p β graphs hgraphs w hw A l hs
  have hn := ClockedInnerLimits.nonneighbor_tendsto_zero p β (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A) (ClockedHaltingLosses.decorated_bound p β A)
    graphs hgraphs w hw l hs
  have hb := he.add (hn.const_mul 2)
  simp only [mul_zero, add_zero] at hb
  exact squeeze_zero (fun i => crossLoss_nonneg p (graphs i) (w i) (hw i))
    (fun i => crossLoss_le p (graphs i) (w i) (hw i)) hb

end TuranUniversality.StructuralThree.ClockedJoinedClassErrors
