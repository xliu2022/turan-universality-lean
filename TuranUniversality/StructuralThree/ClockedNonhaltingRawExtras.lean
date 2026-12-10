module

public import TuranUniversality.StructuralThree.ClockedNonhaltingLeafExtras
public import TuranUniversality.StructuralThree.ClockedRawEdgeLaw
public import TuranUniversality.StructuralThree.ClockedUnmarkedEdgeLaw

@[expose] public section

/-! # Vanishing actual baseline extra edges in every original nonhalting host

The strengthened finite laws preserve the polynomial of the fixed actual
outer extra-edge subgraph. Near-optimal leaves have small physical atoms
and small ambiguity mass, hence few extra edges and a small active endpoint.
The endpoint mean controls the unchanged original inner graph. Both laws,
including the zero-inner-mass law, therefore give a carrier-uniform estimate
on all actual extra edges of the original weighted graph.
-/

noncomputable section

open Filter Topology
open scoped BigOperators Classical

namespace TuranUniversality.StructuralThree.ClockedNonhaltingRawExtras

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  RootedGraphSplit ClockedRawLaw ClockedCoveredExtras ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

def outerExtra (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  (outerGraph p H).edgeDifference (ClockedCandidateBaseline.graph p H)

theorem outerExtra_subset (H : RGraph (p.Roots ⊕ Data) 3) :
    (outerExtra p H).edges ⊆ (outerGraph p H).edges := Finset.sdiff_subset

theorem inner_score_le_mass (H : RGraph (p.Roots ⊕ Data) 3)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    (inner H).edgePolynomial x ≤ innerMass ((endpointData H).image Sum.inr) x := by
  refine (inner H).edgePolynomial_le_vertex_cover_mass _ ?_ x hx
  intro e he
  obtain ⟨a,ha⟩ : e.Nonempty := Finset.card_pos.mp (by rw [(inner H).uniform e he]; decide)
  refine ⟨a,?_,ha⟩
  rw [endpointData_eq]
  exact InnerEndpoints.edge_subset_endpoints (inner H) e he ha

theorem extra_le_outerExtra_add_innerMass (H : RGraph (p.Roots ⊕ Data) 3)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    (H.edgeDifference (ClockedCandidateBaseline.graph p H)).edgePolynomial x ≤
      (outerExtra p H).edgePolynomial x+innerMass ((endpointData H).image Sum.inr) x := by
  have hs : (H.edgeDifference (ClockedCandidateBaseline.graph p H)).edges ⊆
      (outerExtra p H).edges ∪ (inner H).edges := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    have hu : e ∈ (ProtectedPayloadGraph.union (outer H) (inner H)).edges := by
      rwa [union_parts]
    rcases Finset.mem_union.mp hu with ho | hi
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨DecodedPatternOperations.edges_subset_normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H) ho,hn⟩)
    · exact Finset.mem_union_right _ hi
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Finset.prod_nonneg fun a _ => hx.1 a)).trans
    (ModuleReservoirEdit.sum_union_le (outerExtra p H).edges (inner H).edges x hx.1)
  have hi := inner_score_le_mass p H x hx
  change (H.edgeDifference (ClockedCandidateBaseline.graph p H)).edgePolynomial x ≤
    (outerExtra p H).edgePolynomial x+(inner H).edgePolynomial x at hle
  linarith

theorem expectation_bound {Outcome : Type v} (μ : FiniteLaw Outcome)
    (P Y : Outcome → ℝ) (P₀ ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hP : μ.All (fun a => P a ≤ p.scalar.macroMaximum)) (hscore : P₀ ≤ μ.expect P)
    (hY : μ.All (fun a => 0 ≤ Y a ∧ Y a ≤ 1))
    (hgood : μ.All (fun a => p.scalar.macroMaximum-η ≤ P a → Y a ≤ 2*ε)) :
    μ.expect Y ≤ 2*ε+(p.scalar.macroMaximum-P₀)/η := by
  apply (μ.category_expect_bounds_of_deficit P Y P₀ p.scalar.macroMaximum p.scalar.macroMaximum
    η 0 (2*ε) hη le_rfl hP hscore (by norm_num) (by positivity) hY ?_).2
  exact (hY.and hgood).imp fun a ha hnear => ⟨ha.1.1,ha.2 hnear⟩

variable (β : BinaryWord) (hβ : ¬WordHalts β)

include hβ in
theorem raw_bound (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ)) :
    (H.edgeDifference (ClockedCandidateBaseline.graph p H)).edgePolynomial x ≤
      4*ε+2*(p.scalar.macroMaximum-H.edgePolynomial x)/ClockedNonhaltingLeafExtras.threshold p ε W := by
  let η := ClockedNonhaltingLeafExtras.threshold p ε W
  have hη : 0 < η := ClockedNonhaltingLeafExtras.threshold_pos p ε hε W
  have hdef : 0 ≤ (p.scalar.macroMaximum-H.edgePolynomial x)/η :=
    div_nonneg (sub_nonneg.mpr (ClockedNonhaltingBounds.rooted p β hβ H hH x hx)) hη.le
  have hfull := extra_le_outerExtra_add_innerMass p H x hx
  by_cases hzero : innerMass ((endpointData H).image Sum.inr) x = 0
  · obtain ⟨c,C,hscore⟩ := ClockedUnmarkedEdgeLaw.exists_law p H x β hH hx hzero
    have hupper := ClockedUnmarkedLaw.all_score_le p H x c C.toCertificate β hH hx hzero
      p.scalar.macroMaximum le_rfl (ClockedNonhaltingBounds.decorated p β hβ)
    have hb := expectation_bound p C.law (outerGraph p H).edgePolynomial (outerExtra p H).edgePolynomial
      (H.edgePolynomial x) ε η hε.le hη hupper hscore
      (C.probability.imp fun y hy => ⟨RGraph.edgePolynomial_nonneg _ hy.1,RGraph.edgePolynomial_le_one _ y hy⟩) ?_
    · rw [C.mean_subgraph (outerExtra p H) (outerExtra_subset p H)] at hb
      rw [hzero,add_zero] at hfull
      change _ ≤ 4*ε+2*(p.scalar.macroMaximum-H.edgePolynomial x)/η
      rw [mul_div_assoc]
      linarith
    · apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
      intro y hy hnear
      have h := (ClockedNonhaltingLeafExtras.result_bounds p β hβ
        (ClockedUnmarkedLaw.resultOfLeaf p H x c C.toCertificate β hH hx hzero y hy)
        ε hε W hW (by rwa [ClockedUnmarkedLaw.result_score])).1
      change ((outerGraph p H).edgeDifference (ClockedCandidateBaseline.graph p (outerGraph p H))).edgePolynomial y ≤ _ at h
      simpa only [ClockedCandidateBaseline.graph_normalized,outerExtra] using h
  · have ha : 0 < innerMass ((endpointData H).image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm hzero)
    obtain ⟨C,hscore⟩ := ClockedRawEdgeLaw.exists_law p H x β hH hx ha
    have hupper := ClockedRawLaw.all_score_le p H x C.toCertificate β hH hx
      p.scalar.macroMaximum le_rfl (ClockedNonhaltingBounds.decorated p β hβ)
    have hgood : C.law.All (fun s =>
        p.scalar.macroMaximum-η ≤ ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x) s →
        (outerExtra p H).edgePolynomial s.2 ≤ 2*ε ∧ s.2 s.1 ≤ 2*ε) := by
      apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
      intro s hs hnear
      have h := ClockedNonhaltingLeafExtras.result_bounds p β hβ
        (ClockedRawLaw.resultOfLeaf p H x C.toCertificate β hH hx s hs)
        ε hε W hW (by rwa [ClockedRawLaw.result_score])
      obtain ⟨hExtra,hActive⟩ := h
      constructor
      · change ((outerGraph p H).edgeDifference (ClockedCandidateBaseline.graph p (outerGraph p H))).edgePolynomial s.2 ≤ _ at hExtra
        simpa only [ClockedCandidateBaseline.graph_normalized,outerExtra] using hExtra
      · have he : activeMass p β (ClockedRawLaw.resultOfLeaf p H x C.toCertificate β hH hx s hs) = s.2 s.1 := by
          change s.2 (.inr (ClockedRawLaw.selectedData p H x C.toCertificate s hs)) = _
          rw [ClockedRawLaw.selectedData_eq]
        rwa [he] at hActive
    have he := expectation_bound p C.law
      (ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x))
      (fun s => (outerExtra p H).edgePolynomial s.2) (H.edgePolynomial x) ε η hε.le hη hupper hscore
      (C.probability.imp fun s hs => ⟨RGraph.edgePolynomial_nonneg _ hs.1,RGraph.edgePolynomial_le_one _ s.2 hs⟩)
      (hgood.imp fun _ hs hnear => (hs hnear).1)
    have hm := expectation_bound p C.law
      (ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x))
      (fun s => s.2 s.1) (H.edgePolynomial x) ε η hε.le hη hupper hscore
      (C.probability.imp fun s hs => ⟨hs.1 s.1,(Finset.single_le_sum
        (fun v _ => hs.1 v) (Finset.mem_univ s.1)).trans_eq hs.2⟩)
      (hgood.imp fun _ hs hnear => (hs hnear).2)
    rw [C.mean_subgraph (outerExtra p H) (outerExtra_subset p H)] at he
    rw [C.mean_active] at hm
    change innerMass ((endpointData H).image Sum.inr) x ≤ _ at hm
    change _ ≤ 4*ε+2*(p.scalar.macroMaximum-H.edgePolynomial x)/η
    rw [mul_div_assoc]
    linarith

include hβ in
theorem exists_deficit_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ (Data : Type u) [Fintype Data] [DecidableEq Data]
      (H : RGraph (p.Roots ⊕ Data) 3),RootedGraphPatterns.Free (p.rootedFamily β) H →
      ∀ x,ProbabilityWeights x → p.scalar.macroMaximum-δ ≤ H.edgePolynomial x →
        (H.edgeDifference (ClockedCandidateBaseline.graph p H)).edgePolynomial x < ε := by
  obtain ⟨W,hW⟩ := exists_nat_ge (32/(ε/8))
  let η := ClockedNonhaltingLeafExtras.threshold p (ε/8) W
  have hη : 0 < η := ClockedNonhaltingLeafExtras.threshold_pos p _ (by positivity) W
  refine ⟨η*ε/8,by positivity,?_⟩
  intro Data _ _ H hH x hx hnear
  have h := raw_bound p β hβ H hH x hx (ε/8) (by positivity) W hW
  have hd : (p.scalar.macroMaximum-H.edgePolynomial x)/η ≤ ε/8 := by
    apply (div_le_iff₀ hη).mpr
    linarith
  change _ ≤ 4*(ε/8)+2*(p.scalar.macroMaximum-H.edgePolynomial x)/η at h
  rw [mul_div_assoc] at h
  linarith

include hβ in
/-- Actual baseline extra edges vanish in the original coordinates of every
nonhalting near-extremal rooted sequence, without coverage hypotheses. -/
theorem extra_tendsto_zero {I : Type v} {X : I → Type u}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
    (H : ∀ i,RGraph (p.Roots ⊕ X i) 3)
    (hH : ∀ i,RootedGraphPatterns.Free (p.rootedFamily β) (H i))
    (x : ∀ i,p.Roots ⊕ X i → ℝ) (hx : ∀ i,ProbabilityWeights (x i))
    (l : Filter I) (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 p.scalar.macroMaximum)) :
    Tendsto (fun i => ((H i).edgeDifference (ClockedCandidateBaseline.graph p (H i))).edgePolynomial (x i))
      l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (RGraph.edgePolynomial_nonneg _ (hx i).1)
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := exists_deficit_threshold.{u} p β hβ ε hε
    have ht := (tendsto_order.mp hscore).1 (p.scalar.macroMaximum-δ) (by linarith)
    exact ht.mono fun i hi => hd (X i) (H i) (hH i) (x i) (hx i) hi.le

end TuranUniversality.StructuralThree.ClockedNonhaltingRawExtras
