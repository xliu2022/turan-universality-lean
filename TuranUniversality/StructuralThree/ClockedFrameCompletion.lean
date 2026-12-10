module

public import TuranUniversality.StructuralThree.ActualRootCliqueCompletion
public import TuranUniversality.StructuralThree.CandidateFrameDensity
public import TuranUniversality.StructuralThree.ClockedCompletionLoss
public import TuranUniversality.Density.WeightedHomCoupling

@[expose] public section

/-! # A legal full-frame completion on the original rooted carrier

Complete the actual two-root codes and root-block links, and then add the
root clique. All operations retain the original candidate classes and the
original weights. The resulting graph is still free for the actual clocked
catalogue, so every added-edge loss is bounded by the original score deficit.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualRootedLinks

open Weighted

universe u v
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

theorem rootLink_union_dataOnly (G J : RGraph (Roots ⊕ Data) 3)
    (hJ : RootedPositivePatterns.DataOnly J) (d : Data) :
    (RootedModel.ofRGraph (ProtectedPayloadGraph.union G J)).rootLink d =
      (RootedModel.ofRGraph G).rootLink d := by
  ext e
  rw [RootedModel.mem_rootLink,RootedModel.mem_rootLink,mem_ofRGraph,mem_ofRGraph,
    ProtectedPayloadGraph.mem_union_edges]
  constructor
  · rintro (he | he)
    · exact he
    · have hzero : e = ∅ := by simpa using hJ _ he
      have hc := J.uniform _ he
      simp [hzero] at hc
  · exact Or.inl

end TuranUniversality.StructuralThree.ActualRootedLinks

namespace TuranUniversality.StructuralThree.ClockedFrameCompletion

open scoped BigOperators
open Weighted TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

omit [Fintype Data] in
theorem rootCompletion_free (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) :
    RootedGraphPatterns.Free (p.rootedFamily β) (ActualRootCliqueCompletion.graph H) := by
  let L := StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (StructuralClockedMachine.rules p.padding β)
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  have hn := ActualRootCliqueCompletion.model_preserved _ _ _ _ _ _ _ _ hm
  have hsem := (RootedStrictComplete.semantic_iff (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    L _ (inner H) (endpointData H)).mpr hn
  have hh := (RootedCompleteCompiler.model_iff_union (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (RootedStrictComplete.separated L) _ (inner H) (endpointData H)
    hn.endpoint.endpoint_eq hn.endpoint.outer
    (RootedStrictComplete.positive_separated L (StructuralWindowCompiler.positive _ _ _ _))).mpr hsem
  rw [← ActualRootCliqueCompletion.graph_union,union_parts] at hh
  exact hh

variable {β}

theorem normalized_code_fixed (H : RGraph (p.Roots ⊕ Data) 3) :
    ActualCodeCompletion.graph (codePairs p.scalar.codes) (ClockedCompletionLoss.normalized p H) =
      ClockedCompletionLoss.normalized p H := by
  let N := DecodedPatternOperations.normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H)
  have hn : ActualCodeCompletion.graph (codePairs p.scalar.codes) N = N :=
    DecodedPatternOperations.normalize_code_fixed _ _ _
  have hlink (d : Data) :
      (RootedModel.ofRGraph (ClockedCompletionLoss.normalized p H)).rootLink d =
        (RootedModel.ofRGraph N).rootLink d :=
    ActualRootedLinks.rootLink_union_dataOnly N (inner H) (inner_dataOnly H) d
  have hm : RootedModel.ofRGraph (ActualCodeCompletion.graph (codePairs p.scalar.codes)
      (ClockedCompletionLoss.normalized p H)) =
      RootedModel.ofRGraph (ClockedCompletionLoss.normalized p H) := by
    apply ActualRootedLinks.model_ext_of_links
    · exact ActualCodeCompletion.graph_rootTriples _ _
    · intro d
      rw [ActualCodeCompletion.graph_rootLink,hlink]
      have h := ActualCodeCompletion.graph_rootLink (codePairs p.scalar.codes) N d
      rw [hn] at h
      exact h.symm
    · exact ActualCodeCompletion.graph_dataLink _ _
    · exact ActualCodeCompletion.graph_dataTriples _ _
  have h := congrArg RootedModel.toRGraph hm
  simpa only [RootedModel.toRGraph_ofRGraph] using h

def completed (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  ActualRootCliqueCompletion.graph (ClockedCompletionLoss.normalized p H)

theorem completed_free (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) :
    RootedGraphPatterns.Free (p.rootedFamily β) (completed p H) :=
  rootCompletion_free p β _ (ClockedCompletionLoss.normalized_free p β H hH)

theorem edges_subset_completed (H : RGraph (p.Roots ⊕ Data) 3) : H.edges ⊆ (completed p H).edges :=
  (ClockedCompletionLoss.edges_subset_normalized p H).trans (ActualRootCliqueCompletion.edges_subset _)

theorem completed_rootTriples (H : RGraph (p.Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (completed p H)).rootTriples = Finset.univ.powersetCard 3 :=
  ActualRootCliqueCompletion.graph_rootTriples _

theorem completed_code_fixed (H : RGraph (p.Roots ⊕ Data) 3) :
    ActualCodeCompletion.graph (codePairs p.scalar.codes) (completed p H) = completed p H := by
  rw [completed,ActualRootCliqueCompletion.codeCompletion_commute,normalized_code_fixed]

theorem completed_candidates (H : RGraph (p.Roots ⊕ Data) 3) (d : Data) :
    GuardedRootCode.candidates (codePairs p.scalar.codes) (completed p H) d =
      GuardedRootCode.candidates (codePairs p.scalar.codes) H d := by
  rw [completed,ActualRootCliqueCompletion.candidates_graph]
  rw [← ActualCodeCompletion.candidates_bridge,ClockedCompletionLoss.normalized,
    ActualRootedLinks.rootLink_union_dataOnly _ _ (inner_dataOnly H),
    ActualCodeCompletion.candidates_bridge,DecodedPatternOperations.candidates_normalize,
    RootedDataRestriction.candidates_outer]

def candidateFrameProduct (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) : ℝ :=
  (∏ r, x (.inl r)) * ∏ i : Fin 3, ActualCandidateMass.mass (codePairs p.scalar.codes) H
    (fun B => B = {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i})
    (fun d => x (.inr d))

theorem completed_frame_density (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (x : p.Roots ⊕ Data → ℝ) :
    p.frame.weightedHomDensity (completed p H) x = candidateFrameProduct p H x := by
  have h := p.candidate_frame_density_eq β (completed p H) (completed_free p H hH)
    (completed_rootTriples p H) (completed_code_fixed p H) (fun r => x (.inl r)) (fun d => x (.inr d))
  have hx : Sum.elim (fun r => x (.inl r)) (fun d => x (.inr d)) = x := by
    funext a
    cases a <;> rfl
  rw [hx] at h
  simpa only [candidateFrameProduct,ActualCandidateMass.mass,ActualCandidateMass.dataClass,
    completed_candidates] using h

theorem completed_score_le (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    (completed p H).edgePolynomial x ≤ F :=
  ClockedGlobalUpper.rooted_score_le p β F hmacro hbound _ (completed_free p H hH) x hx

/-- Missing roots, codes and block incidences all use the original score
deficit and the original weights, with no coverage or declaration premise. -/
theorem frame_density_deficit (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    candidateFrameProduct p H x - 6*p.frame.edges.card*(F-H.edgePolynomial x) ≤
      p.frame.weightedHomDensity H x := by
  have hc := (p.frame.weightedHomDensity_sub_bounds H (completed p H)
    (edges_subset_completed p H) x hx).2
  have hu := completed_score_le p F hmacro hbound H hH x hx
  rw [completed_frame_density p H hH x] at hc
  norm_num [Nat.factorial] at hc
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hu (H.edgePolynomial x))
    (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  linarith

end TuranUniversality.StructuralThree.ClockedFrameCompletion
