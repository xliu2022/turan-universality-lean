module

public import TuranUniversality.StructuralThree.ClockedCandidateBaseline
public import TuranUniversality.StructuralThree.ActualModuleExtras
public import TuranUniversality.StructuralThree.RootedExtraIdentity
public import TuranUniversality.Density.WeightedVertexDeletion

@[expose] public section

/-! # Extra edges of actual covered clocked hosts -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedCoveredExtras

open TuranUniversality.Computation Effective Weighted ClockedFixedParameters StructuralPhysicalTypes RootedGraphSplit
  ActualCandidatePartition ActualDeclaredNormalization ClockedResultAmbiguity
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem neutral_not_domain (e : Module) :
    neutral (StructuralClockedMachine.terminal p.padding) ∉
      StructuralLocalGrammar.domain (StructuralClockedMachine.terminal p.padding)
        (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) e := by
  fin_cases e <;> simp [StructuralLocalGrammar.domain,modules,masters,horizontals,
    nonterminalMasters,timeCenters,timeHorizontals,outputs,seeds,neutral,master,horizontal,
    output,payload,phase]

theorem declared_extra_le (β : BinaryWord)
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (kind : Data → p.PhysicalKinds)
    (hdecl : ∀ a,GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})
    (z : p.Roots → ℝ) (x : Data → ℝ) (hz : ∀ r,0 ≤ z r) (hx : ∀ a,0 ≤ x a)
    (hz1 : ∑ r,z r ≤ 1) (hx1 : ∑ a,x a ≤ 1)
    (ω : ℝ) (hω : 0 ≤ ω) (hsmall : ∀ a,kind a ≠ neutral (StructuralClockedMachine.terminal p.padding) → x a ≤ ω) :
    (G.edgeDifference (ClockedCandidateBaseline.graph p G)).edgePolynomial (Sum.elim z x) ≤ ω := by
  let T := SaturatedReservoirEdit.presentation p.scalar kind
  have hbase : ClockedCandidateBaseline.graph p G = T.graph := by
    apply ClockedCandidateBaseline.graph_of_declared
    intro a
    simpa only [RootedDataRestriction.candidates_outer] using hdecl a
  have h3 : (RootedModel.ofRGraph G).rootTriples \ (RootedModel.ofRGraph T.graph).rootTriples = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro q hq
    have hq' : q ∈ (Finset.univ : Finset p.Roots).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(RootedModel.ofRGraph G).rootTriples_uniform q hq⟩
    simpa only [SaturatedPresentation.graph,ActualRootedLinks.ofRGraph_toRGraph,
      SaturatedPresentation.model,TypedModel.model,LinkData.model_rootTriples,TypedModel.links] using hq'
  have h2 (a : Data) : (RootedModel.ofRGraph G).rootLink a \ (RootedModel.ofRGraph T.graph).rootLink a = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    simpa only [SaturatedPresentation.graph,ActualRootedLinks.ofRGraph_toRGraph,
      SaturatedPresentation.model,TypedModel.rootLink,T,SaturatedReservoirEdit.presentation] using
      ActualDeclaredScore.rootLink_subset_of_declared (codePairs p.scalar.codes) G a (kind a) (hdecl a)
  have hd : (RootedModel.ofRGraph G).dataTriples = ∅ :=
    (ActualRootedLinks.isOuter_iff_dataTriples_empty G).mp houter
  have hlocal := StructuralCausalRules.local_avoidance
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock G
    (StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
      (StructuralClockedMachine.rules p.padding β) G hG)
  have hdom : ∀ e a,a ∈ (modules (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) e).domain
      (typePartition kind) → x a ≤ ω := by
    intro e a ha
    apply hsmall a
    intro he
    have hm := (ActualModuleLinkBounds.mem_domain (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) kind e a).mp ha
    exact neutral_not_domain p e (he ▸ hm)
  have hlink (r : p.Roots) :
      (∑ q ∈ (RootedModel.ofRGraph G).dataLink r \ (RootedModel.ofRGraph T.graph).dataLink r,
        ∏ a ∈ q,x a) ≤ ω*∑ a,x a := by
    rw [SaturatedPresentation.graph_dataLink,SaturatedReservoirEdit.presentation_dataLink]
    have ht := ActualModuleExtras.dataLink_extras_le (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
      G hlocal hcover kind hdecl r x ω hω hx hdom
    cases hb : p.scalar.rootBlock r <;> simpa only [hb,p.modules] using ht
  rw [hbase,RootedExtraIdentity.polynomial]
  simp only [h3,h2,hd,Finset.empty_sdiff,Finset.sum_empty,mul_zero,Finset.sum_const_zero,
    zero_add,add_zero]
  calc
    _ ≤ ∑ r,z r*(ω*∑ a,x a) := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hlink r) (hz r)
    _ = (∑ r,z r)*(ω*∑ a,x a) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1*(ω*1) := mul_le_mul hz1 (mul_le_mul_of_nonneg_left hx1 hω)
      (mul_nonneg hω (Finset.sum_nonneg fun a _ => hx a)) (by norm_num)
    _ = ω := by ring

theorem baseline_embedding {Data' : Type*} [Fintype Data'] [DecidableEq Data']
    (G : RGraph (p.Roots ⊕ Data) 3) (f : Data' ↪ Data) :
    RootedDataEmbedding.graph (ClockedCandidateBaseline.graph p G) f =
      ClockedCandidateBaseline.graph p (RootedDataEmbedding.graph G f) := by
  have hk : ∀ a,ClockedCandidateBaseline.kind p G (f a) =
      ClockedCandidateBaseline.kind p (RootedDataEmbedding.graph G f) a := by
    intro a
    exact ClockedCandidateBaseline.kind_congr p _ _ _ _ (RootedDataEmbedding.candidates _ _ _ _).symm
  have hh := SaturatedReservoirEdit.graph_eq_inverseImage p.scalar
    (ClockedCandidateBaseline.kind p (RootedDataEmbedding.graph G f))
    (ClockedCandidateBaseline.kind p G) f hk f.injective
  change (ClockedCandidateBaseline.graph p G).inverseImage (Sum.map id f) =
    ClockedCandidateBaseline.graph p (RootedDataEmbedding.graph G f) at hh
  rw [← hh]
  ext q
  simp only [RootedDataEmbedding.graph,RGraph.mem_functionalPullback,RGraph.mem_inverseImage]

theorem extra_embedding {Data' : Type*} [Fintype Data'] [DecidableEq Data']
    (G : RGraph (p.Roots ⊕ Data) 3) (f : Data' ↪ Data) :
    RootedDataEmbedding.graph (G.edgeDifference (ClockedCandidateBaseline.graph p G)) f =
      (RootedDataEmbedding.graph G f).edgeDifference
        (ClockedCandidateBaseline.graph p (RootedDataEmbedding.graph G f)) := by
  rw [RootedDataEmbedding.graph_eq_pullback,RGraph.edgeDifference_pullback,
    ← RootedDataEmbedding.graph_eq_pullback,← RootedDataEmbedding.graph_eq_pullback,
    baseline_embedding]

theorem covered_extra_le (β : BinaryWord)
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z x))
    (ω : ℝ) (hω : 0 ≤ ω)
    (hsmall : ∀ a k,GuardedRootCode.candidates (codePairs p.scalar.codes) G a = {k} →
      k ≠ neutral (StructuralClockedMachine.terminal p.padding) → x a ≤ ω) :
    (G.edgeDifference (ClockedCandidateBaseline.graph p G)).edgePolynomial (Sum.elim z x) ≤
      ω+ambiguousMass (codePairs p.scalar.codes) G x := by
  let E := codePairs p.scalar.codes
  let D := Declared E G
  let f : D ↪ Data := Function.Embedding.subtype _
  let G' := RootedDataEmbedding.graph G f
  have ho : RootShadow.IsOuter G' := RootedDataEmbedding.isOuter G f houter
  have hc : DecodedMatchingExtraction.Covered (outer G') Finset.univ := by
    rw [RootedDataRestriction.outer_eq G' ho]
    exact RootedDataEmbedding.covered G f Finset.univ
      (by simpa only [RootedDataRestriction.outer_eq G houter] using hcover) (fun _ => Finset.mem_univ _)
  have hg : RootedGraphPatterns.Free (p.rootedFamily β) G' := RootedDataEmbedding.free _ G f hG
  have hdecl : ∀ d : D,GuardedRootCode.candidates E (outer G') d = {ActualCandidatePartition.kind E G d} := by
    intro d
    rw [RootedDataEmbedding.candidates_outer,RootedDataRestriction.candidates_outer]
    exact candidates_declared E G d
  have hroot : ∑ r,z r ≤ 1 := by
    have hx0 : 0 ≤ ∑ a,x a := Finset.sum_nonneg fun a _ => hp.1 (.inr a)
    have htotal : (∑ r,z r)+(∑ a,x a) = 1 := by
      simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hp.2
    linarith
  have hdata : ∑ d : D,x d.val ≤ 1 := by
    have hi : Function.Injective (fun d : D => (Sum.inr d.val : p.Roots ⊕ Data)) :=
      fun _ _ h => Subtype.ext (Sum.inr.inj h)
    have he : (∑ d : D,x d.val) = ∑ v ∈ Finset.univ.image (fun d : D => (Sum.inr d.val : p.Roots ⊕ Data)),
        Sum.elim z x v := by
      rw [Finset.sum_image (fun a _ b _ h => hi h)]
      rfl
    rw [he]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hp.1 v)).trans_eq hp.2
  have hgood := declared_extra_le p β G' ho hg hc (ActualCandidatePartition.kind E G) hdecl
    z (fun d : D => x d.val) (fun r => hp.1 (.inl r)) (fun d => hp.1 (.inr d.val))
    hroot hdata ω hω (fun d hk => hsmall d.val _ (candidates_declared E G d) hk)
  have hd := (G.edgeDifference (ClockedCandidateBaseline.graph p G)).edgePolynomial_le_pullback_add_mass
    (RootedDataEmbedding.embedding f) (Sum.elim z x) hp
  have hweights : (Sum.elim z x) ∘ RootedDataEmbedding.embedding f =
      Sum.elim z (fun d : D => x d.val) := by funext v; cases v <;> rfl
  rw [hweights,← RootedDataEmbedding.graph_eq_pullback,extra_embedding] at hd
  have hmass : (∑ v ∈ Finset.univ.filter (fun v : p.Roots ⊕ Data =>
      v ∉ Set.range (RootedDataEmbedding.embedding f)),Sum.elim z x v) = ambiguousMass E G x := by
    have hr (r : p.Roots) : (Sum.inl r : p.Roots ⊕ Data) ∈
        Set.range (RootedDataEmbedding.embedding f) := ⟨.inl r,rfl⟩
    have ha (a : Data) : (Sum.inr a : p.Roots ⊕ Data) ∈
        Set.range (RootedDataEmbedding.embedding f) ↔ (GuardedRootCode.candidates E G a).card = 1 := by
      constructor
      · rintro ⟨r | d,hd⟩
        · cases hd
        · have he : d.val = a := Sum.inr.inj hd
          exact he ▸ d.property
      · intro h
        exact ⟨.inr ⟨a,h⟩,rfl⟩
    simp only [Finset.sum_filter,Fintype.sum_sum_type,hr,ha,not_true_eq_false,
      ite_false,Finset.sum_const_zero,zero_add,Sum.elim_inr]
    rw [ActualCandidateMass.ambiguous_eq,ActualCandidateMass.mass_eq_sum]
  rw [hmass] at hd
  change (G'.edgeDifference (ClockedCandidateBaseline.graph p G')).edgePolynomial
    (Sum.elim z (fun d : D => x d.val)) + ambiguousMass E G x ≥ _ at hd
  linarith

theorem result_extra_le (β : BinaryWord) (R : ReductionResult p β (Data := Data))
    (ω : ℝ) (hω : 0 ≤ ω)
    (hsmall : ∀ a k,GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a = {k} →
      k ≠ neutral (StructuralClockedMachine.terminal p.padding) → R.terminal.weights (.inr a) ≤ ω) :
    (R.outerGraph.edgeDifference (ClockedCandidateBaseline.graph p R.outerGraph)).edgePolynomial R.terminal.weights ≤
      ω+ambiguousMass (codePairs p.scalar.codes) R.outerGraph (fun a => R.terminal.weights (.inr a)) := by
  let S := ProtectedReducedBridge.dataSupport R.terminal.weights
  have h := covered_extra_le p β (OrdinaryDecoratedSupport.graph R) (OrdinaryDecoratedSupport.isOuter R)
    (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
    (OrdinaryDecoratedSupport.covered R) (OrdinaryDecoratedSupport.rootWeight R)
    (OrdinaryDecoratedSupport.dataWeight R) (OrdinaryDecoratedSupport.probability R) ω hω
    (fun a k ha hk => hsmall a.val k (by
      rw [← OrdinaryDecoratedSupport.candidates R a,RootedDataRestriction.candidates_outer]
      exact ha) hk)
  rw [ActualCandidateMass.support_ambiguous] at h
  have he : RootedDataRestriction.graph
      (R.outerGraph.edgeDifference (ClockedCandidateBaseline.graph p R.outerGraph)) S =
      (OrdinaryDecoratedSupport.graph R).edgeDifference
        (ClockedCandidateBaseline.graph p (OrdinaryDecoratedSupport.graph R)) :=
    extra_embedding p R.outerGraph (Function.Embedding.subtype (· ∈ S))
  have hp := RootedDataRestriction.edgePolynomial
    (R.outerGraph.edgeDifference (ClockedCandidateBaseline.graph p R.outerGraph)) S
    (OrdinaryDecoratedSupport.rootWeight R) (fun a => R.terminal.weights (.inr a))
    R.terminal.weights_zero_off_support
  rw [he,OrdinaryDecoratedSupport.split_weights] at hp
  change (OrdinaryDecoratedSupport.graph R |>.edgeDifference
    (ClockedCandidateBaseline.graph p (OrdinaryDecoratedSupport.graph R))).edgePolynomial
      (Sum.elim (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R)) = _ at hp
  rwa [hp] at h

def activeMass (β : BinaryWord) (R : ReductionResult p β (Data := Data)) : ℝ :=
  match R.terminal.active with
  | none => 0
  | some a => R.terminal.weights (.inr a)

theorem activeMass_nonneg (β : BinaryWord) (R : ReductionResult p β (Data := Data)) :
    0 ≤ activeMass p β R := by
  unfold activeMass
  split
  · exact le_rfl
  · exact R.terminal.probability.1 _

theorem activeMass_le_one (β : BinaryWord) (R : ReductionResult p β (Data := Data)) :
    activeMass p β R ≤ 1 := by
  unfold activeMass
  split
  · norm_num
  · exact (Finset.single_le_sum (fun v _ => R.terminal.probability.1 v) (Finset.mem_univ _)).trans_eq R.terminal.probability.2

theorem result_active_le (β : BinaryWord) (R : ReductionResult p β (Data := Data))
    (ω : ℝ) (hω : 0 ≤ ω)
    (hsmall : ∀ a k,GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a = {k} →
      k ≠ neutral (StructuralClockedMachine.terminal p.padding) → R.terminal.weights (.inr a) ≤ ω) :
    activeMass p β R ≤ ω+
      ambiguousMass (codePairs p.scalar.codes) R.outerGraph (fun a => R.terminal.weights (.inr a)) := by
  have hw : 0 ≤ ambiguousMass (codePairs p.scalar.codes) R.outerGraph (fun a => R.terminal.weights (.inr a)) :=
    Finset.sum_nonneg fun a _ => R.terminal.probability.1 (.inr a.val)
  unfold activeMass
  cases ha : R.terminal.active with
  | none => exact add_nonneg hω hw
  | some a =>
    by_cases hd : (GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a).card = 1
    · obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hd
      have hpay := R.active_declared_payload a ha k hk
      exact (hsmall a _ hpay (by simp [payload,neutral])).trans (le_add_of_nonneg_right hw)
    · let b : Ambiguous (codePairs p.scalar.codes) R.outerGraph := ⟨a,hd⟩
      have hb : R.terminal.weights (.inr a) ≤
          ambiguousMass (codePairs p.scalar.codes) R.outerGraph (fun a => R.terminal.weights (.inr a)) :=
        Finset.single_le_sum (fun d _ => R.terminal.probability.1 (.inr d.val)) (Finset.mem_univ b)
      linarith

end TuranUniversality.StructuralThree.ClockedCoveredExtras
