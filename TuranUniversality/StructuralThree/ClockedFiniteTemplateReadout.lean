module

public import TuranUniversality.StructuralThree.ClockedUniformRootedSequence
public import TuranUniversality.StructuralThree.ClockedTemplateExtremalReadout
public import TuranUniversality.StructuralThree.ClockedV5Assembly

@[expose] public section

/-! # Finite original-template approximation implies the whole V5 conclusion

The explicit remaining input is an epsilon-delta edit estimate on actual
finite rooted graphs.  No limit classification, optimizing role masses,
or inner limit is assumed.  Ordinary uniform extremal approximants and a
cofinal diagonal choice supply all analytic hypotheses of the actual
phase readout, including diffuse reservoir weights.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFiniteTemplateReadout

open Density TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore RootedCanonicalPresentation RootedGraphSplit Filter CylinderPhysicalModel
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

universe u

/-- A finite, original-carrier edit approximation.  The entire actual
inner graph is retained in the role template. -/
def FiniteTemplateApprox (p : Parameters) : Prop :=
  ∀ (β : BinaryWord) (A : History p β) (ε : ℝ),0 < ε →
    ∃ δ : ℝ,0 < δ ∧ ∀ (Data : Type u) [Fintype Data] [DecidableEq Data]
      (H : RGraph (p.Roots ⊕ Data) 3),RootedGraphPatterns.Free (p.rootedFamily β) H →
      ∀ (x : p.Roots ⊕ Data → ℝ),ProbabilityWeights x →
      densityScore p β - δ ≤ H.edgePolynomial x →
      ∃ (phase : Bool) (ρ : p.Roots ⊕ Data → ProfileCoord A),
        (∀ r,ρ (.inl r) = .inl r) ∧
        (∀ v,ρ v = .inr (.inl payload) ↔ v ∈ (endpointData H).image Sum.inr) ∧
        (H.edgeSymmDifference (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial x < ε

/-- Only the finite edit estimate remains as an input.  Whole ordinary
extremal profiles are covered by the two actual optimizing phase images. -/
theorem reverseInclusion_of_finiteTemplateApprox (p : Parameters)
    (happrox : FiniteTemplateApprox.{0} p) : ClockedV5Assembly.ReverseInclusion p := by
  classical
  intro β A W hW
  obtain ⟨N,θ,H,hN,hsize,hH,hx,_,_,_,hscore,hprof⟩ :=
    ClockedUniformRootedSequence.exists_uniform_rooted_sequence p β W hW
  let x n := pushforwardWeight (collapse (θ n)) (fun _ : Fin (N n) => (N n : ℝ)⁻¹)
  have hx' (n) : ProbabilityWeights (x n) := hx n
  have hs : Tendsto (fun n => (H n).edgePolynomial (x n)) atTop (𝓝 (densityScore p β)) := hscore
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have hε (n) : 0 < ε n := by dsimp [ε]; positivity
  choose δ hδ happ using fun n => happrox β A (ε n) (hε n)
  have hnear (n) : ∀ᶠ m in atTop,densityScore p β - δ n ≤ (H m).edgePolynomial (x m) :=
    ((tendsto_order.mp hs).1 _ (sub_lt_self _ (hδ n))).mono (fun _ h => h.le)
  have hchoose (n) : ∃ m,n ≤ m ∧ densityScore p β - δ n ≤ (H m).edgePolynomial (x m) :=
    ((eventually_ge_atTop n).and (hnear n)).exists
  choose φ hφge hφnear using hchoose
  have hφ : Tendsto φ atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hn.trans (hφge n)
  choose phase ρ hroot hpayload hedit using fun n =>
    happ n (Data (θ (φ n))) (H (φ n)) (hH (φ n)) (x (φ n)) (hx' (φ n)) (hφnear n)
  have hsmall := ClockedUniformRootedSequence.reservoirSquares_tendsto_zero p
    (N ∘ φ) (fun n => θ (φ n)) (fun n => hN (φ n)) (hsize.comp hφ) ρ hroot
  have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have heditlim : Tendsto (fun n => ((H (φ n)).edgeSymmDifference
      (p.historyRoleTemplate β A (phase n) (ρ n) (inner (H (φ n))))).edgePolynomial (x (φ n)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heps
      (fun n => RGraph.edgePolynomial_nonneg _ (hx' (φ n)).1) (fun n => (hedit n).le)
  exact ClockedTemplateExtremalReadout.original_limit_mem_two_optimal_images p β A
    (fun n => H (φ n)) (fun n => hH (φ n)) (fun n => x (φ n)) (fun n => hx' (φ n))
    (hs.comp hφ) ρ hpayload phase W hsmall heditlim (hprof.comp hφ)

/-- The finite estimate is an explicit obligation, not an asserted theorem. -/
theorem structuralV5Statement_of_finiteTemplateApprox (p : Parameters)
    (happrox : FiniteTemplateApprox.{0} p) : Registry.structuralV5Statement :=
  ClockedV5Assembly.structuralV5Statement_of_reverseInclusion p
    (reverseInclusion_of_finiteTemplateApprox p happrox)

end TuranUniversality.StructuralThree.ClockedFiniteTemplateReadout
