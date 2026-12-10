module

public import TuranUniversality.StructuralThree.RoleSubstitutionProfiles
public import TuranUniversality.StructuralThree.WeightedRestrictedCollisions

@[expose] public section

/-! # Role templates on the unchanged original carrier

The payload is an entire induced inner graph.  Named roles need not have
small vertex weights: only roles allowed to repeat in an outer edge can
cause a collision discrepancy in the finite sampling argument.
-/

namespace TuranUniversality.StructuralThree.RoleTemplateGraph

open Density
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w t
variable {Roles : Type u} {U : Type v} {V : Type w} {Z : Type t}
  [Fintype Roles] [DecidableEq Roles] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]

def graph (P : FiniteRolePattern Roles 3) (o : Roles) (ρ : V → Roles) (J : RGraph V 3) :
    RGraph V 3 :=
  ProtectedPayloadGraph.union (P.graph ρ)
    (J.keepVertices (Finset.univ.filter (fun v => ρ v = o)))

omit [Fintype Roles] in
theorem mem_graph (P : FiniteRolePattern Roles 3) (o : Roles) (ρ : V → Roles)
    (J : RGraph V 3) (e : Finset V) :
    e ∈ (graph P o ρ J).edges ↔
      (e.card = 3 ∧ e.val.map ρ ∈ P.edges) ∨
      (e ∈ J.edges ∧ ∀ v ∈ e, ρ v = o) := by
  simp only [graph,ProtectedPayloadGraph.mem_union_edges,FiniteRolePattern.mem_graph,
    RGraph.mem_keepVertices]
  have hs : e ⊆ Finset.univ.filter (fun v => ρ v = o) ↔ ∀ v ∈ e, ρ v = o := by
    constructor
    · intro h v hv
      exact (Finset.mem_filter.mp (h hv)).2
    · intro h v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h v hv⟩
  rw [hs]

def RepeatOnly (P : FiniteRolePattern Roles 3) (D : Finset Roles) : Prop :=
  ∀ m ∈ P.edges, ∀ r, r ∉ D → m.count r ≤ 1

def collisionSet (ρ : V → Roles) (D : Finset Roles) : Finset V :=
  Finset.univ.filter (fun v => ρ v ∈ D)

omit [Fintype Roles] [Fintype U] [DecidableEq V] in
theorem injOn_of_pattern (P : FiniteRolePattern Roles 3) (D : Finset Roles)
    (hD : RepeatOnly P D) (ρ : V → Roles) (f : U → V)
    (hcol : ¬ WeightedRestrictedCollisions.Collision (collisionSet ρ D) f)
    (e : Finset U) (he : e.val.map (ρ ∘ f) ∈ P.edges) : Set.InjOn f (↑e : Set U) := by
  intro a ha b hb hab
  by_contra hn
  have hrole : ρ (f a) ∉ D := by
    intro h
    exact hcol ⟨a,b,hn,hab,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hc := hD _ he _ hrole
  have hp : ({a,b} : Finset U) ⊆ e.filter (fun u => ρ (f a) = (ρ ∘ f) u) := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha,rfl⟩
    · exact Finset.mem_filter.mpr ⟨hb,congrArg ρ hab⟩
  have hcard := Finset.card_le_card hp
  have hcount : (e.val.map (ρ ∘ f)).count (ρ (f a)) =
      (e.filter (fun u => ρ (f a) = (ρ ∘ f) u)).card := by
    simp only [Multiset.count_map,← Finset.filter_val,Finset.card]
  rw [hcount] at hc
  rw [Finset.card_pair hn] at hcard
  omega

omit [Fintype Roles] in
theorem isHom_iff (P : FiniteRolePattern Roles 3) (o : Roles) (D : Finset Roles)
    (hD : RepeatOnly P D) (ρ : V → Roles) (J : RGraph V 3) (H : RGraph U 3) (f : U → V)
    (hcol : ¬ WeightedRestrictedCollisions.Collision (collisionSet ρ D) f) :
    H.IsHom (graph P o ρ J) f ↔
      RoleSubstitution.Compatible P o H (ρ ∘ f) (J.inverseImage f) := by
  constructor
  · intro hh e he
    have hi := hh.injOn_edge he
    obtain h | h := (mem_graph P o ρ J _).mp (hh e he)
    · left
      rw [Finset.image_val_of_injOn hi,Multiset.map_map] at h
      exact h.2
    · right
      refine ⟨?_,(J.mem_inverseImage f e).mpr ⟨H.uniform e he,h.1⟩⟩
      intro u hu
      exact h.2 _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  · intro hh e he
    apply (mem_graph P o ρ J _).mpr
    rcases hh e he with ho | ⟨hp,hi⟩
    · have hinj := injOn_of_pattern P D hD ρ f hcol e ho
      left
      refine ⟨by rw [Finset.card_image_of_injOn hinj,H.uniform e he],?_⟩
      rw [Finset.image_val_of_injOn hinj,Multiset.map_map]
      exact ho
    · right
      refine ⟨((J.mem_inverseImage f e).mp hi).2,?_⟩
      rintro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact hp u hu

omit [Fintype Roles] [Fintype V] in
theorem compatible_change_off_payload (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (θ : U → Roles) (J : RGraph V 3) (f g : U → V)
    (hfg : ∀ u, θ u = o → f u = g u) :
    RoleSubstitution.Compatible P o H θ (J.inverseImage f) ↔
      RoleSubstitution.Compatible P o H θ (J.inverseImage g) := by
  rw [RoleSubstitution.compatible_inverseImage_iff,RoleSubstitution.compatible_inverseImage_iff]
  apply and_congr_right
  intro ho
  have he (e : Finset U) (he : e ∈ (RoleSubstitution.requiredGraph P H θ).edges) :
      e.image f = e.image g := Finset.image_congr (fun u hu => hfg u (ho e he u hu))
  constructor
  · intro hf e he'
    rw [← he e he']
    exact hf e he'
  · intro hg e he'
    rw [he e he']
    exact hg e he'

def couplingMap (ρ : V → Roles) (o : Roles) : V × (V × Z) → Roles × (V × Z) :=
  fun p => (ρ p.1,(if ρ p.1 = o then p.1 else p.2.1,p.2.2))

theorem coupling_isHom_iff (P : FiniteRolePattern Roles 3) (o : Roles) (D : Finset Roles)
    (hD : RepeatOnly P D) (ρ : V → Roles) (J : RGraph V 3) (H : RGraph U 3)
    (f : U → V × (V × Z)) (hz : Function.Injective (fun u => (f u).2.2))
    (hcol : ¬ WeightedRestrictedCollisions.Collision (collisionSet ρ D) (fun u => (f u).1)) :
    H.IsHom (graph P o ρ J) (fun u => (f u).1) ↔
      H.IsHom (RoleSubstitution.graph P o (J.inverseImage (Prod.fst : V × Z → V)))
        (couplingMap ρ o ∘ f) := by
  let θ := fun u => ρ (f u).1
  let g := fun u => (if θ u = o then (f u).1 else (f u).2.1,(f u).2.2)
  have hg : Function.Injective g := by
    intro a b h
    have hs := congrArg (Prod.snd : V × Z → Z) h
    exact hz hs
  have hm : (fun u => (θ u,g u)) = couplingMap ρ o ∘ f := rfl
  rw [isHom_iff P o D hD ρ J H _ hcol,← hm,
    RoleSubstitution.isHom_sample_iff P o H _ θ g hg]
  have hc := compatible_change_off_payload P o H θ J (fun u => (f u).1)
    (Prod.fst ∘ g) (fun u hu => by simp [g,hu])
  simpa only [RoleSubstitution.compatible_inverseImage_iff,RGraph.isHom_inverseImage_iff,
    θ,Function.comp_def] using hc

end TuranUniversality.StructuralThree.RoleTemplateGraph
