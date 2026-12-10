module

public import TuranUniversality.StructuralThree.ClockedGoodSampleCertificate
public import TuranUniversality.StructuralThree.ClockedGoodReferenceSelection
public import TuranUniversality.StructuralThree.ClockedSamplerEditBound
public import TuranUniversality.StructuralThree.ClockedReferenceWeightedTemplate
public import TuranUniversality.StructuralThree.ClockedFiniteTemplateReadout
public import TuranUniversality.StructuralThree.FiniteTemplateErrorBudget

@[expose] public section

/-! # Every actual near-extremal rooted graph has an original role template

The entire argument is finite and uniform in the original vertex carrier.
Genuine independent samples supply one fixed coherent reference; its full
palette controls the sampled edit before expectation is transferred back
to the original weights.  The complete original inner graph is retained.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFiniteTemplateApproximation

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples ClassRepresentativeSampling IndependentVectorSampling
  ClockedSampledHeavyClasses ClockedUniformSampling RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

universe u

theorem finiteTemplateApprox (p : Parameters) : ClockedFiniteTemplateReadout.FiniteTemplateApprox.{u} p := by
  intro β A E hE
  let F := ClockedClosedCore.densityScore p β
  let factor := ClockedGoodReferenceSelection.factor p A
  have hfactor : 0 ≤ factor := ClockedGoodReferenceSelection.factor_nonneg p A
  obtain ⟨a,ha,q,hq,_,hsmall,hbudget⟩ :=
    FiniteTemplateErrorBudget.exists_half_max_budget factor E hfactor hE
  obtain ⟨η,hη,huniform⟩ := ClockedGoodSampleCertificate.exists_uniform.{u,u} p β A
  obtain ⟨δ₀,hδ₀,hcertificate⟩ := huniform a ha
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨R,hsampler⟩ := ClockedUniformSampling.exists_uniform.{u} p β A δ q η hδ hq hη
  refine ⟨R.sourceTolerance,R.sourceTolerance_pos,?_⟩
  intro Data _ _ H hH x hx hnear
  obtain ⟨Q⟩ := hsampler Data H hH x hx hnear
  let c := ActualExteriorClusters.fullClass H x
  let S := selected p H x R.cutoff
  let y := Q.baseWeights
  have hy : ProbabilityWeights y := Q.probability
  have hmass : 0 < payloadMass p H y := by
    have hs := Q.selected_mass none Q.none_selected
    rw [cell_mass_payload] at hs
    exact Q.cutoff_pos.trans_le hs
  have hdata : (endpointData H).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [payloadMass_eq,he,Finset.sum_empty] at hmass
    exact (lt_irrefl 0) hmass
  obtain ⟨a₀,_⟩ := hdata
  let L := distribution p H y c S R.count hy a₀
  let Good := ClockedSamplingEvents.Good p β H y c S R.count a₀ δ
  let τ := R.cutoff + δ*q/32
  have hc (ω : Slot S R.count → Data) (hg : Good ω) :
      Nonempty (ClockedGoodSampleCertificate.Certificate p β A H y c S R.count a₀ ω η a τ
        (result p H y c S R.count β hH hy hmass Q.count_pos Q.none_selected a₀ ω hg.1 hg.2.1)) := by
    apply hcertificate Data H y Data c S R.count hH hy hmass Q.count_pos Q.none_selected
      a₀ ω τ hg.1 hg.2.1
    · exact (sub_le_sub_left hδ₀' F).trans hg.2.2
    · exact Q.residual_small
    · exact Q.unselected_mass_le
  obtain ⟨ω₀,_,hg₀,hmismatch⟩ := ClockedGoodReferenceSelection.exists_reference p A H y c S
    R.count (η/2) hy a₀ δ q (Q.good_failure a₀) hsmall
    (fun ω hg => (Classical.choice (hc ω hg)).invariants)
    (fun ω hg => (Classical.choice (hc ω hg)).macro_card)
  let B₀ := Classical.choice (hc ω₀ hg₀)
  let e₀ := B₀.names
  let phase := B₀.selection.phase
  let ρ := ClockedReferenceRoles.role p H y c S (η/2) A e₀
  let T := ClockedReferenceRoles.outerTemplate p H y c S (η/2) A e₀ phase
  let value := ClockedGoodReferenceSelection.value p H y c S R.count (η/2)
  have hpayload (v) : ρ v = Sum.inr (Sum.inl CylinderPhysicalModel.payload) ↔
      v ∈ (endpointData H).image Sum.inr := by
    obtain ⟨j,hj,he⟩ := B₀.payload_index
    exact ClockedReferenceRoles.payload_iff p H y c S (η/2) A e₀ j hj he v
  have hgood : L.All (fun ω => Good ω → value ω = value ω₀ →
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial
        (weights p H y c S R.count ω) ≤ 2*a) := by
    apply L.all_of_forall
    intro ω hg hv
    let B := Classical.choice (hc ω hg)
    have hagree := ClockedSampledArrayAgreement.canonical_agreement p A H y c S R.count
      (η/2) phase B.selection.phase ω₀ ω
      (B₀.selection.namedDataEmbedding B₀.neutral B₀.neutral_kind)
      (B.selection.namedDataEmbedding B.neutral B.neutral_kind)
      e₀ B.names B₀.points B.points B₀.named_palette B.named_palette hv
    exact (ClockedSampledTemplateEdit.edit_lt p H y c S R.count β hH hy hmass Q.count_pos
      Q.none_selected a₀ ω hg.1 hg.2.1 A B.selection B.neutral B.neutral_kind
      (η/2) (half_pos hη) e₀ B.names B.points phase hagree.1 hagree.2 B.bounds a
      B.edit_lt B.ambiguity_lt).le
  let Ω := max τ (a + Real.sqrt a)
  have hΩ : 0 ≤ Ω := (add_nonneg ha.le (Real.sqrt_nonneg a)).trans (le_max_right _ _)
  have hout := Q.original_outer_edit_le_reference a₀ hx T
    (ClockedReferenceRoles.outerTemplate_isOuter p H y c S (η/2) A e₀ phase)
    value (value ω₀) a factor ha.le hmismatch hgood
    (macroClasses p H y c S (η/2)) Ω hΩ
    (ClockedReferenceTemplateBounds.macro_kernel_zero p H y c S (η/2) A e₀ phase
      (fun r => y (.inl r))) B₀.outside_mass
  have hfull := ClockedReferenceWeightedTemplate.full_edit_le_outer_add_deficit p H y c S (η/2)
    A e₀ phase hH x hx hpayload
  have hnear' : F - ClockedSamplingThresholds.tolerance p β F R.classError ≤ H.edgePolynomial x :=
    (sub_le_sub_left R.sourceTolerance_errors F).trans hnear
  have hwithin := ((ClockedSamplingThresholds.errors_le p β F
    (ClockedClosedCore.macro_lt_densityScore p β A) (ClockedHaltingLosses.decorated_bound p β A)
    H hH x hx R.classError R.classError_pos hnear').1).trans R.classError_score
  have hdeficit : F - H.edgePolynomial x ≤ δ*q/64 := by
    have hs := R.sourceTolerance_score
    linarith
  have hres := R.residual_score
  have hcut := R.cutoff_le hq.le
  have hδq : δ*q ≤ q := by nlinarith
  have hδq2 : δ*q^2 ≤ q^2 := mul_le_of_le_one_left (sq_nonneg q) hδ1
  have hτ : τ ≤ q^2/256+q/32 := by dsimp [τ]; linarith
  have hΩbound : Ω ≤ max (q^2/256+q/32) (a+Real.sqrt a) :=
    max_le_max hτ le_rfl
  refine ⟨phase,ρ,fun _ => rfl,hpayload,?_⟩
  have hbound : (H.edgeSymmDifference (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial x ≤
      2*a+(factor+1)*q+max (q^2/256+q/32) (a+Real.sqrt a)/2+q/8 := by
    change ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial x ≤
      2*a+(factor+1)*q+ClockedJoinedClassErrors.withinLoss p H x+Ω/2+
        (1/2:ℝ)/R.count+δ*q/32+δ*q/64 at hout
    change (H.edgeSymmDifference (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial x ≤
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial x +
        (F-H.edgePolynomial x) at hfull
    linarith
  exact hbound.trans_lt (hbudget.trans (by linarith))

theorem reverseInclusion (p : Parameters) : ClockedV5Assembly.ReverseInclusion p :=
  ClockedFiniteTemplateReadout.reverseInclusion_of_finiteTemplateApprox p (finiteTemplateApprox p)

/-- The literal strengthened Theorem 1.3, with no remaining structural premise. -/
theorem structuralV5Statement : Registry.structuralV5Statement :=
  ClockedFiniteTemplateReadout.structuralV5Statement_of_finiteTemplateApprox fixed (finiteTemplateApprox fixed)

end TuranUniversality.StructuralThree.ClockedFiniteTemplateApproximation
