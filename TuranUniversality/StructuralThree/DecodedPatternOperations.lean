module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns
public import TuranUniversality.StructuralThree.ActualCodeCompletion
public import TuranUniversality.StructuralThree.RootBlockUnion

@[expose] public section

/-! # Actual completion operations preserve finite decoded rules

Code completion and root-block union preserve every semantic input of a
fully guarded decoded pattern. Hence they preserve exactly the same finite
decoded rules, including endpoint certificates in the unchanged inner graph.
The combined operation adds actual edges and reaches a common fixed point
of these two operations. No claim about arbitrary raw forbidden families or
the complete machine-specific unlabelled compiler is made here.
-/

namespace TuranUniversality.StructuralThree.DecodedPatternOperations

open DecodedGuardedPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Roots] [Fintype Data] [Fintype Kind]

omit [DecidableEq Block] in
theorem relation_codeCompletion (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) (a c : Data) :
    Relation block (ActualCodeCompletion.graph E G) b a c ↔
      Relation block G b a c := by
  simp only [Relation, ActualCodeCompletion.oneRoot_edge_iff]

omit [DecidableEq Block] in
theorem occurs_codeCompletion (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) :
    Occurs E block (ActualCodeCompletion.graph E G) J P ↔ Occurs E block G J P :=
  occurs_congr E block _ G J J (ActualCodeCompletion.candidates_graph E G)
    (relation_codeCompletion E block G) (ActualCodeCompletion.shadow_iff E G)
    (fun _ => Iff.rfl) P

omit [DecidableEq Block] in
theorem free_codeCompletion (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block L (ActualCodeCompletion.graph E G) J ↔ Free E block L G J :=
  free_congr E block _ G J J (ActualCodeCompletion.candidates_graph E G)
    (relation_codeCompletion E block G) (ActualCodeCompletion.shadow_iff E G)
    (fun _ => Iff.rfl) L

theorem relation_blockUnion (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) (a c : Data) :
    Relation block (RootBlockUnion.graph block G) b a c ↔ Relation block G b a c :=
  RootBlockUnion.blockRelation_graph block G b a c

theorem occurs_blockUnion (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) :
    Occurs E block (RootBlockUnion.graph block G) J P ↔ Occurs E block G J P :=
  occurs_congr E block _ G J J (RootBlockUnion.candidates_graph block E G)
    (relation_blockUnion block G) (RootBlockUnion.shadow_graph block G)
    (fun _ => Iff.rfl) P

theorem free_blockUnion (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block L (RootBlockUnion.graph block G) J ↔ Free E block L G J :=
  free_congr E block _ G J J (RootBlockUnion.candidates_graph block E G)
    (relation_blockUnion block G) (RootBlockUnion.shadow_graph block G)
    (fun _ => Iff.rfl) L

/-- The two operations affect disjoint actual edge shapes and commute. -/
theorem codeCompletion_blockUnion_commute (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) :
    ActualCodeCompletion.graph E (RootBlockUnion.graph block G) =
      RootBlockUnion.graph block (ActualCodeCompletion.graph E G) := by
  have h : Weighted.RootedModel.ofRGraph
      (ActualCodeCompletion.graph E (RootBlockUnion.graph block G)) =
      Weighted.RootedModel.ofRGraph
        (RootBlockUnion.graph block (ActualCodeCompletion.graph E G)) := by
    apply ActualRootedLinks.model_ext_of_links
    · simp only [ActualCodeCompletion.graph_rootTriples, RootBlockUnion.rootTriples_graph]
    · intro a
      simp only [ActualCodeCompletion.graph_rootLink, RootBlockUnion.rootLink_graph]
    · intro i
      have hlinks : (Weighted.RootedModel.ofRGraph (ActualCodeCompletion.graph E G)).dataLink =
          (Weighted.RootedModel.ofRGraph G).dataLink :=
        funext (ActualCodeCompletion.graph_dataLink E G)
      simp only [ActualCodeCompletion.graph_dataLink, RootBlockUnion.dataLink_graph,
        RootBlockUnion.blockLink, hlinks]
    · simp only [ActualCodeCompletion.graph_dataTriples, RootBlockUnion.dataTriples_graph]
  have h' := congrArg Weighted.RootedModel.toRGraph h
  simpa only [Weighted.RootedModel.toRGraph_ofRGraph] using h'

/-- Common completion of the root-block incidences and two-root codes. -/
def normalize (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 :=
  ActualCodeCompletion.graph E (RootBlockUnion.graph block G)

theorem normalize_code_fixed (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) :
    ActualCodeCompletion.graph E (normalize E block G) = normalize E block G :=
  ActualCodeCompletion.idempotent E (RootBlockUnion.graph block G)

theorem normalize_block_fixed (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) :
    RootBlockUnion.graph block (normalize E block G) = normalize E block G := by
  unfold normalize
  rw [← codeCompletion_blockUnion_commute, RootBlockUnion.graph_idempotent]

theorem normalize_idempotent (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) :
    normalize E block (normalize E block G) = normalize E block G := by
  change ActualCodeCompletion.graph E (RootBlockUnion.graph block (normalize E block G)) = _
  rw [normalize_block_fixed, normalize_code_fixed]

theorem candidates_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    GuardedRootCode.candidates E (normalize E block G) a =
      GuardedRootCode.candidates E G a := by
  simp only [normalize, ActualCodeCompletion.candidates_graph, RootBlockUnion.candidates_graph]

theorem compatible_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (a : Data) (k : Kind) :
    GuardedRootCode.CodeCompatible E (normalize E block G) a k ↔
      GuardedRootCode.CodeCompatible E G a k := by
  simp only [normalize, ActualCodeCompletion.compatible_graph_iff,
    RootBlockUnion.codeCompatible_graph]

theorem relation_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (b : Block) (a c : Data) :
    Relation block (normalize E block G) b a c ↔ Relation block G b a c := by
  simp only [normalize, relation_codeCompletion, relation_blockUnion]

theorem shadow_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (a c : Data) :
    RootShadow.Adjacent (normalize E block G) a c ↔ RootShadow.Adjacent G a c := by
  simp only [normalize, ActualCodeCompletion.shadow_iff, RootBlockUnion.shadow_graph]

theorem free_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block L (normalize E block G) J ↔ Free E block L G J := by
  simp only [normalize, free_codeCompletion, free_blockUnion]

theorem isOuter_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G) :
    RootShadow.IsOuter (normalize E block G) :=
  ActualCodeCompletion.isOuter E _ ((RootBlockUnion.isOuter_graph_iff block G).mpr hG)

theorem edges_subset_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3) :
    G.edges ⊆ (normalize E block G).edges :=
  (RootBlockUnion.edges_subset_graph block G).trans (ActualCodeCompletion.edges_subset E _)

theorem union_edges_subset_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) :
    (ProtectedPayloadGraph.union G J).edges ⊆
      (ProtectedPayloadGraph.union (normalize E block G) J).edges := by
  intro e he
  rw [ProtectedPayloadGraph.mem_union_edges] at he ⊢
  exact he.imp (fun h => edges_subset_normalize E block G h) id

/-- The comparison is on the actual union with the entire inner graph. -/
theorem union_score_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
      (ProtectedPayloadGraph.union (normalize E block G) J).edgePolynomial x :=
  (ProtectedPayloadGraph.union G J).edgePolynomial_mono _
    (union_edges_subset_normalize E block G J) hx

end TuranUniversality.StructuralThree.DecodedPatternOperations
