module

public import TuranUniversality.StructuralThree.DecodedModelNormalization

@[expose] public section

/-! # Completing the actual root clique preserves the decoded model

Only triples consisting entirely of named roots are added. Candidate
sets, one-root relations, the Boolean shadow and the inner decoration
remain literal equalities. This gives an actual legal completion, rather
than an assumed dense root frame.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualRootCliqueCompletion

open Weighted DecodedGuardedPatterns

universe u v w t s
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots]

def clique : RGraph (Roots ⊕ Data) 3 where
  edges := (Finset.univ.powersetCard 3).image (fun e : Finset Roots => e.image Sum.inl)
  uniform e he := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    exact (Finset.mem_powersetCard.mp hp).2

def graph (G : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 :=
  ProtectedPayloadGraph.union G clique

theorem edges_subset (G : RGraph (Roots ⊕ Data) 3) : G.edges ⊆ (graph G).edges :=
  Finset.subset_union_left

theorem root_image_mem (G : RGraph (Roots ⊕ Data) 3) (e : Finset Roots) (he : e.card = 3) :
    e.image Sum.inl ∈ (graph G).edges :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩,rfl⟩)

theorem data_edge_iff (G : RGraph (Roots ⊕ Data) 3)
    (e : Finset (Roots ⊕ Data)) (d : Data) (hd : Sum.inr d ∈ e) :
    e ∈ (graph G).edges ↔ e ∈ G.edges := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · exact he
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hd
      cases hr
  · intro he
    exact edges_subset G he

@[simp] theorem graph_rootTriples (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph G)).rootTriples = Finset.univ.powersetCard 3 := by
  ext e
  constructor
  · intro he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (RootedModel.ofRGraph (graph G)).rootTriples_uniform e he⟩
  · intro he
    apply (RootedModel.mem_rootTriples _ _).mpr
    apply (ActualRootedLinks.mem_ofRGraph _ _ _).mpr
    have heq : e.disjSum (∅ : Finset Data) = e.image Sum.inl := by
      ext v
      cases v <;> simp
    rw [heq]
    exact root_image_mem G e (Finset.mem_powersetCard.mp he).2

@[simp] theorem graph_rootLink (G : RGraph (Roots ⊕ Data) 3) (d : Data) :
    (RootedModel.ofRGraph (graph G)).rootLink d = (RootedModel.ofRGraph G).rootLink d := by
  ext e
  rw [RootedModel.mem_rootLink,RootedModel.mem_rootLink,
    ActualRootedLinks.mem_ofRGraph,ActualRootedLinks.mem_ofRGraph]
  exact data_edge_iff G _ d (by simp)

theorem oneRoot_edge_iff (G : RGraph (Roots ⊕ Data) 3) (r : Roots) (a b : Data) :
    ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ Data)) ∈ (graph G).edges ↔
      ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges :=
  data_edge_iff G _ a (by simp)

@[simp] theorem graph_dataLink (G : RGraph (Roots ⊕ Data) 3) (r : Roots) :
    (RootedModel.ofRGraph (graph G)).dataLink r = (RootedModel.ofRGraph G).dataLink r := by
  ext e
  by_cases he : e.card = 2
  · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp he
    rw [ActualRootedLinks.dataPair_mem,ActualRootedLinks.dataPair_mem]
    exact oneRoot_edge_iff G r a b
  · constructor
    · intro h
      exact False.elim (he ((RootedModel.ofRGraph (graph G)).dataLink_uniform r e h))
    · intro h
      exact False.elim (he ((RootedModel.ofRGraph G).dataLink_uniform r e h))

@[simp] theorem graph_dataTriples (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph G)).dataTriples = (RootedModel.ofRGraph G).dataTriples := by
  ext e
  by_cases he : e.Nonempty
  · obtain ⟨a,ha⟩ := he
    rw [RootedModel.mem_dataTriples,RootedModel.mem_dataTriples,
      ActualRootedLinks.mem_ofRGraph,ActualRootedLinks.mem_ofRGraph]
    exact data_edge_iff G _ a (by simpa using ha)
  · have hzero : e.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    constructor
    · intro h
      have hc := (RootedModel.ofRGraph (graph G)).dataTriples_uniform e h
      omega
    · intro h
      have hc := (RootedModel.ofRGraph G).dataTriples_uniform e h
      omega

theorem isOuter (G : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G) :
    RootShadow.IsOuter (graph G) := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty,graph_dataTriples]
  exact (ActualRootedLinks.isOuter_iff_dataTriples_empty G).mp hG

theorem shadow_iff (G : RGraph (Roots ⊕ Data) 3) (a b : Data) :
    RootShadow.Adjacent (graph G) a b ↔ RootShadow.Adjacent G a b := by
  simp only [RootShadow.Adjacent,oneRoot_edge_iff]

theorem relation_iff (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) (a c : Data) : Relation block (graph G) b a c ↔ Relation block G b a c := by
  simp only [Relation,oneRoot_edge_iff]

variable [Fintype Kind] [DecidableEq Kind]

@[simp] theorem candidates_graph (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (d : Data) :
    GuardedRootCode.candidates E (graph G) d = GuardedRootCode.candidates E G d := by
  rw [← ActualCodeCompletion.candidates_bridge,graph_rootLink,
    ActualCodeCompletion.candidates_bridge]

omit [Fintype Kind] [DecidableEq Kind] in
theorem compatible_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (d : Data) (k : Kind) :
    GuardedRootCode.CodeCompatible E (graph G) d k ↔ GuardedRootCode.CodeCompatible E G d k := by
  rw [ActualCodeCompletion.compatible_iff_rootLink_subset,
    ActualCodeCompletion.compatible_iff_rootLink_subset,graph_rootLink]

theorem free_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block L (graph G) J ↔ Free E block L G J :=
  free_congr E block _ G J J (candidates_graph E G) (relation_iff block G)
    (shadow_iff G) (fun _ => Iff.rfl) L

theorem model_preserved {C : Type s} [DecidableEq C]
    (P : RGraph C 3) (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U) :
    DecodedModelNormalization.IsModel P E payload block L (graph G) J U := by
  apply DecodedModelNormalization.of_conditions P E payload block L _ J U
    h.endpoint.endpoint_eq h.endpoint.inner_free (isOuter G h.endpoint.outer)
  · intro a ha c hc hac hadj
    exact h.endpoint.shadow_independent a ha c hc hac ((shadow_iff G a c).mp hadj)
  · intro a ha
    exact (compatible_iff E G a payload).mpr (h.endpoint.endpoint_compatible a ha)
  · exact (free_iff E block L G J).mpr h.rules
  · intro a
    rw [candidates_graph]
    exact h.code_legal a

theorem graph_union (G J : RGraph (Roots ⊕ Data) 3) :
    graph (ProtectedPayloadGraph.union G J) = ProtectedPayloadGraph.union (graph G) J := by
  apply RGraph.ext
  ext e
  simp only [graph,ProtectedPayloadGraph.mem_union_edges]
  tauto

variable [Fintype Data]

theorem codeCompletion_commute (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) :
    ActualCodeCompletion.graph E (graph G) = graph (ActualCodeCompletion.graph E G) := by
  have h : RootedModel.ofRGraph (ActualCodeCompletion.graph E (graph G)) =
      RootedModel.ofRGraph (graph (ActualCodeCompletion.graph E G)) := by
    apply ActualRootedLinks.model_ext_of_links
    · simp only [ActualCodeCompletion.graph_rootTriples,graph_rootTriples]
    · intro d
      simp only [ActualCodeCompletion.graph_rootLink,graph_rootLink]
    · intro r
      simp only [ActualCodeCompletion.graph_dataLink,graph_dataLink]
    · simp only [ActualCodeCompletion.graph_dataTriples,graph_dataTriples]
  have h' := congrArg RootedModel.toRGraph h
  simpa only [RootedModel.toRGraph_ofRGraph] using h'

end TuranUniversality.StructuralThree.ActualRootCliqueCompletion
