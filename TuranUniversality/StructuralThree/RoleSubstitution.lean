module

public import TuranUniversality.Density.FiniteProfiles
public import TuranUniversality.StructuralThree.ProtectedPayloadGraph
public import TuranUniversality.Density.WeightedInducedPatterns

@[expose] public section

/-! # Substitution into an actual finite multiset role pattern

Every outer edge is specified by its multiset of roles. A distinguished
role carries a full inner three-graph. This construction includes repeated
reservoir roles and retains every edge of the inner graph.
-/

namespace TuranUniversality.StructuralThree.RoleSubstitution

open Density
open scoped BigOperators Classical

universe u v w
variable {Roles : Type u} {U : Type v} {V : Type w}
  [Fintype Roles] [DecidableEq Roles] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

def graph (P : FiniteRolePattern Roles 3) (o : Roles) (J : RGraph V 3) :
    RGraph (Roles × V) 3 :=
  ProtectedPayloadGraph.union (P.graph Prod.fst) ((J.inverseImage Prod.snd).keepVertices
    (Finset.univ.filter (fun v => v.1 = o)))

theorem mem_graph (P : FiniteRolePattern Roles 3) (o : Roles) (J : RGraph V 3)
    (e : Finset (Roles × V)) :
    e ∈ (graph P o J).edges ↔
      (e.card = 3 ∧ e.val.map Prod.fst ∈ P.edges) ∨
      (e.card = 3 ∧ e.image Prod.snd ∈ J.edges ∧ ∀ v ∈ e, v.1 = o) := by
  simp only [graph, ProtectedPayloadGraph.union, Finset.mem_union, FiniteRolePattern.mem_graph,
    RGraph.mem_keepVertices, RGraph.mem_inverseImage]
  have hh : e ⊆ Finset.univ.filter (fun v : Roles × V => v.1 = o) ↔
      ∀ v ∈ e, v.1 = o := by
    constructor
    · intro h v hv
      exact (Finset.mem_filter.mp (h hv)).2
    · intro h v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h v hv⟩
  rw [hh]
  tauto

def Compatible (P : FiniteRolePattern Roles 3) (o : Roles) (H : RGraph U 3)
    (θ : U → Roles) (K : RGraph U 3) : Prop :=
  ∀ e ∈ H.edges, e.val.map θ ∈ P.edges ∨ ((∀ u ∈ e, θ u = o) ∧ e ∈ K.edges)

def requiredGraph (P : FiniteRolePattern Roles 3) (H : RGraph U 3)
    (θ : U → Roles) : RGraph U 3 where
  edges := H.edges.filter (fun e => e.val.map θ ∉ P.edges)
  uniform e he := H.uniform e (Finset.mem_filter.mp he).1

def OuterCompatible (P : FiniteRolePattern Roles 3) (o : Roles) (H : RGraph U 3)
    (θ : U → Roles) : Prop :=
  ∀ e ∈ (requiredGraph P H θ).edges, ∀ u ∈ e, θ u = o

omit [Fintype Roles] [Fintype U] in
theorem compatible_iff (P : FiniteRolePattern Roles 3) (o : Roles) (H : RGraph U 3)
    (θ : U → Roles) (K : RGraph U 3) :
    Compatible P o H θ K ↔ OuterCompatible P o H θ ∧
      (requiredGraph P H θ).edges ⊆ K.edges := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e he
      have hh := Finset.mem_filter.mp he
      exact ((h e hh.1).resolve_left hh.2).1
    · intro e he
      have hh := Finset.mem_filter.mp he
      exact ((h e hh.1).resolve_left hh.2).2
  · rintro ⟨ho,hk⟩ e he
    by_cases hm : e.val.map θ ∈ P.edges
    · exact Or.inl hm
    · have hf : e ∈ (requiredGraph P H θ).edges := Finset.mem_filter.mpr ⟨he,hm⟩
      exact Or.inr ⟨ho e hf,hk hf⟩

omit [Fintype Roles] [Fintype V] in
theorem compatible_inverseImage_iff (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (θ : U → Roles) (J : RGraph V 3) (f : U → V) :
    Compatible P o H θ (J.inverseImage f) ↔
      OuterCompatible P o H θ ∧ (requiredGraph P H θ).IsHom J f := by
  rw [compatible_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    exact ((J.mem_inverseImage f e).mp (h he)).2
  · intro h e he
    exact (J.mem_inverseImage f e).mpr ⟨(requiredGraph P H θ).uniform e he,h e he⟩

theorem image_mem_iff (P : FiniteRolePattern Roles 3) (o : Roles) (J : RGraph V 3)
    (θ : U → Roles) (f : U → V) (hf : Function.Injective f) (e : Finset U)
    (he : e.card = 3) :
    e.image (fun u => (θ u,f u)) ∈ (graph P o J).edges ↔
      e.val.map θ ∈ P.edges ∨
        ((∀ u ∈ e, θ u = o) ∧ e ∈ (J.inverseImage f).edges) := by
  have hpair : Function.Injective (fun u => (θ u,f u)) := by
    intro u v h
    exact hf (congrArg Prod.snd h)
  have hmap : (e.image (fun u => (θ u,f u))).val.map Prod.fst = e.val.map θ := by
    rw [Finset.image_val_of_injOn hpair.injOn, Multiset.map_map]
    rfl
  have himage : (e.image (fun u => (θ u,f u))).image Prod.snd = e.image f := by
    rw [Finset.image_image]
    rfl
  rw [mem_graph, Finset.card_image_of_injective _ hpair, he, hmap, himage]
  simp only [true_and, Finset.forall_mem_image, RGraph.mem_inverseImage, he]
  tauto

theorem isHom_sample_iff (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (J : RGraph V 3) (θ : U → Roles) (f : U → V)
    (hf : Function.Injective f) :
    H.IsHom (graph P o J) (fun u => (θ u,f u)) ↔
      Compatible P o H θ (J.inverseImage f) := by
  constructor
  · intro hh e he
    exact (image_mem_iff P o J θ f hf e (H.uniform e he)).mp (hh e he)
  · intro hh e he
    exact (image_mem_iff P o J θ f hf e (H.uniform e he)).mpr (hh e he)

end TuranUniversality.StructuralThree.RoleSubstitution
