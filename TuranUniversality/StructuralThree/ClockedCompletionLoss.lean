module

public import TuranUniversality.StructuralThree.ClockedGlobalUpper

/-!
# Original-weight code and block completion loss vanishes at the maximum

Normalization adds actual two-root code edges and root-block incidences
on the original carrier, retaining the complete original inner graph.
The exact finite family remains avoided.  Consequently its weighted
missing-edge sum is bounded by the original score deficit, without a
coverage assumption or any change of the original probability weights.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedCompletionLoss

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit DecodedPatternOperations

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

noncomputable def normalized (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  ProtectedPayloadGraph.union
    (normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H)) (inner H)

noncomputable def codeCompleted (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  ProtectedPayloadGraph.union (ActualCodeCompletion.graph (codePairs p.scalar.codes) (outer H)) (inner H)

theorem edges_subset_normalized (H : RGraph (p.Roots ⊕ Data) 3) : H.edges ⊆ (normalized p H).edges := by
  simpa only [union_parts, normalized] using
    union_edges_subset_normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H) (inner H)

theorem edges_subset_codeCompleted (H : RGraph (p.Roots ⊕ Data) 3) : H.edges ⊆ (codeCompleted p H).edges := by
  intro e he
  have hu : e ∈ (ProtectedPayloadGraph.union (outer H) (inner H)).edges := by simpa only [union_parts] using he
  change e ∈ (ProtectedPayloadGraph.union (ActualCodeCompletion.graph (codePairs p.scalar.codes) (outer H)) (inner H)).edges
  rw [ProtectedPayloadGraph.mem_union_edges] at hu ⊢
  exact hu.imp (fun he => ActualCodeCompletion.edges_subset (codePairs p.scalar.codes) (outer H) he) id

theorem codeCompleted_subset_normalized (H : RGraph (p.Roots ⊕ Data) 3) :
    (codeCompleted p H).edges ⊆ (normalized p H).edges := by
  intro e he
  change e ∈ (ProtectedPayloadGraph.union (ActualCodeCompletion.graph (codePairs p.scalar.codes) (outer H)) (inner H)).edges at he
  change e ∈ (ProtectedPayloadGraph.union (normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H)) (inner H)).edges
  rw [ProtectedPayloadGraph.mem_union_edges] at he ⊢
  apply he.imp _ id
  intro he
  rw [DecodedPatternOperations.normalize, codeCompletion_blockUnion_commute]
  exact RootBlockUnion.edges_subset_graph p.scalar.rootBlock _ he

theorem normalized_free (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) :
    RootedGraphPatterns.Free (p.rootedFamily β) (normalized p H) := by
  let L := StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (StructuralClockedMachine.rules p.padding β)
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  have hn := hm.normalize
  have hsem := (RootedStrictComplete.semantic_iff (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    L _ (inner H) (endpointData H)).mpr hn
  exact (RootedCompleteCompiler.model_iff_union (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (RootedStrictComplete.separated L) _ (inner H) (endpointData H)
    hn.endpoint.endpoint_eq hn.endpoint.outer
    (RootedStrictComplete.positive_separated L (StructuralWindowCompiler.positive _ _ _ _))).mpr hsem

noncomputable def normalizationLoss (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) : ℝ :=
  ∑ e ∈ (normalized p H).edges \ H.edges, ∏ a ∈ e, x a

noncomputable def codeLoss (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) : ℝ :=
  ∑ e ∈ (codeCompleted p H).edges \ H.edges, ∏ a ∈ e, x a

theorem normalizationLoss_eq (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) :
    normalizationLoss p H x = (normalized p H).edgePolynomial x - H.edgePolynomial x := by
  have h := Finset.sum_sdiff (edges_subset_normalized p H) (f := fun e => ∏ a ∈ e, x a)
  unfold normalizationLoss RGraph.edgePolynomial
  linarith

theorem loss_nonneg (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
    (hx : ∀ a, 0 ≤ x a) : 0 ≤ codeLoss p H x ∧ 0 ≤ normalizationLoss p H x := by
  constructor <;> exact Finset.sum_nonneg fun e _ => Finset.prod_nonneg fun a _ => hx a

theorem codeLoss_le_normalizationLoss (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
    (hx : ∀ a, 0 ≤ x a) : codeLoss p H x ≤ normalizationLoss p H x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨codeCompleted_subset_normalized p H (Finset.mem_sdiff.mp he).1,
      (Finset.mem_sdiff.mp he).2⟩
  · exact fun e _ _ => Finset.prod_nonneg fun a _ => hx a

/-- The bound concerns exactly the original weights and the original
missing edges, even when the original data carrier is not covered. -/
theorem losses_le_deficit (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    0 ≤ codeLoss p H x ∧ codeLoss p H x ≤ normalizationLoss p H x ∧
      normalizationLoss p H x ≤ F - H.edgePolynomial x := by
  refine ⟨(loss_nonneg p H x hx.1).1, codeLoss_le_normalizationLoss p H x hx.1, ?_⟩
  rw [normalizationLoss_eq]
  exact sub_le_sub_right (ClockedGlobalUpper.rooted_score_le p β F hmacro hbound (normalized p H)
    (normalized_free p β H hH) x hx) _

theorem normalizationLoss_tendsto_zero (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (H : ℕ → RGraph (p.Roots ⊕ Data) 3) (x : ℕ → p.Roots ⊕ Data → ℝ)
    (hH : ∀ n, RootedGraphPatterns.Free (p.rootedFamily β) (H n))
    (hx : ∀ n, ProbabilityWeights (x n))
    (hscore : Filter.Tendsto (fun n => (H n).edgePolynomial (x n)) Filter.atTop (nhds F)) :
    Filter.Tendsto (fun n => normalizationLoss p (H n) (x n)) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun n => (loss_nonneg p (H n) (x n) (hx n).1).2)
    (fun n => (losses_le_deficit p β F hmacro hbound (H n) (hH n) (x n) (hx n)).2.2)
  simpa only [sub_self] using
    (show Filter.Tendsto (fun _ : ℕ => F) Filter.atTop (nhds F) from tendsto_const_nhds).sub hscore

theorem codeLoss_tendsto_zero (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (H : ℕ → RGraph (p.Roots ⊕ Data) 3) (x : ℕ → p.Roots ⊕ Data → ℝ)
    (hH : ∀ n, RootedGraphPatterns.Free (p.rootedFamily β) (H n))
    (hx : ∀ n, ProbabilityWeights (x n))
    (hscore : Filter.Tendsto (fun n => (H n).edgePolynomial (x n)) Filter.atTop (nhds F)) :
    Filter.Tendsto (fun n => codeLoss p (H n) (x n)) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun n => (loss_nonneg p (H n) (x n) (hx n).1).1)
    (fun n => codeLoss_le_normalizationLoss p (H n) (x n) (hx n).1)
  exact normalizationLoss_tendsto_zero p β F hmacro hbound H x hH hx hscore

end TuranUniversality.StructuralThree.ClockedCompletionLoss
