module

public import TuranUniversality.StructuralThree.ReservoirEdgeTransport
public import TuranUniversality.StructuralThree.CompletedProfile
public import TuranUniversality.Hypergraph.FiniteProfiles

@[expose] public section

/-! # A finite multiset pattern for the actual completed outer model

Three vertices of each reservoir type suffice to record every possible
three-edge. Core and root roles remain distinct named positions.
-/

namespace TuranUniversality.StructuralThree.CompletedRolePattern

open Weighted CompletedProfile

set_option backward.isDefEq.respectTransparency false

variable {Roots Data Kinds Modules Components V W : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Modules] [DecidableEq Modules]
  [Fintype Components] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {S : ScalarData Roots Kinds Modules}

abbrev Actual (Roots Data Kinds V : Type*) := Roots ⊕ (Data ⊕ (Kinds × V))

def role : Actual Roots Data Kinds V → Coord Roots Data Kinds :=
  Sum.map id (Sum.map id Prod.fst)

def realize (a : Coord Roots Data Kinds) (v : V) : Actual Roots Data Kinds V :=
  match a with
  | .inl r => .inl r
  | .inr (.inl d) => .inr (.inl d)
  | .inr (.inr k) => .inr (.inr (k,v))

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype V] [DecidableEq V] in
@[simp] theorem role_realize (a : Coord Roots Data Kinds) (v : V) :
    role (realize a v) = a := by
  rcases a with r | (d | k) <;> rfl

def pattern (P : SaturatedPresentation S Data Components) :
    FiniteRolePattern (Coord Roots Data Kinds) 3 where
  edges := (SaturatedReservoirExtension.presentation P
    (Prod.fst : Kinds × Fin 3 → Kinds)).graph.edges.image (fun e => e.val.map role)
  uniform := by
    intro m hm
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hm
    rw [Multiset.card_map]
    change E.card = 3
    exact
      (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × Fin 3 → Kinds)).graph.uniform E hE

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] in
theorem role_map (f : Kinds × V → Kinds × W) (hf : ∀ a, (f a).1 = a.1)
    (v : Actual Roots Data Kinds V) :
    role (Sum.map id (Sum.map id f) v) = role v := by
  rcases v with r | (d | a)
  · rfl
  · rfl
  · exact congrArg (fun k => Sum.inr (Sum.inr k)) (hf a)

theorem edge_pattern (P : SaturatedPresentation S Data Components)
    (E : Finset (Actual Roots Data Kinds V))
    (hE : E ∈ (SaturatedReservoirExtension.presentation P Prod.fst).graph.edges) :
    E.val.map role ∈ (pattern P).edges := by
  classical
  have hc : Fintype.card E = Fintype.card (Fin 3) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using
      (SaturatedReservoirExtension.presentation P Prod.fst).graph.uniform E hE
  let ix : E ≃ Fin 3 := Fintype.equivOfCardEq hc
  let f : Kinds × V → Kinds × Fin 3 := fun a =>
    (a.1, if ha : Sum.inr (Sum.inr a) ∈ E then ix ⟨_,ha⟩ else 0)
  have hf (a : Kinds × V) : (f a).1 = a.1 := rfl
  have hf₂ (a : Kinds × V) (ha : Sum.inr (Sum.inr a) ∈ E) :
      (f a).2 = ix ⟨Sum.inr (Sum.inr a),ha⟩ := by
    dsimp only [f]
    split
    · rfl
    · contradiction
  have hi : Set.InjOn (Sum.map (id : Roots → Roots) (Sum.map (id : Data → Data) f))
      (↑E : Set (Actual Roots Data Kinds V)) := by
    intro a ha b hb hab
    rcases a with r | (d | a) <;> rcases b with s | (e | b) <;>
      simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl] at hab ⊢
    · exact hab
    · exact hab
    · have hix : ix ⟨Sum.inr (Sum.inr a),ha⟩ = ix ⟨Sum.inr (Sum.inr b),hb⟩ := by
        exact (hf₂ a ha).symm.trans
          ((congrArg (fun z : Kinds × Fin 3 => z.2) hab).trans (hf₂ b hb))
      exact Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val (ix.injective hix)))
  have hm := SaturatedReservoirExtension.graph_edge_map P Prod.fst Prod.fst f hf E hE hi
  refine Finset.mem_image.mpr ⟨E.image (Sum.map id (Sum.map id f)),hm,?_⟩
  rw [Finset.image_val_of_injOn hi,Multiset.map_map]
  exact Multiset.map_congr rfl (fun a _ => role_map f hf a)

omit [Fintype W] [DecidableEq W] in
theorem edge_of_role_equiv (P : SaturatedPresentation S Data Components)
    (E : Finset (Actual Roots Data Kinds (Fin 3)))
    (hE : E ∈ (SaturatedReservoirExtension.presentation P Prod.fst).graph.edges)
    (e : Finset W) (θ : W → Coord Roots Data Kinds) (ix : W → V)
    (hix : Function.Injective (fun w => (θ w,ix w)))
    (a : E ≃ e) (ha : ∀ u, role u.val = θ (a u).val) :
    e.image (fun v => realize (θ v) (ix v)) ∈
      (SaturatedReservoirExtension.presentation P Prod.fst).graph.edges := by
  classical
  obtain ⟨u₀,hu₀⟩ : E.Nonempty := Finset.card_pos.mp (by
    rw [(SaturatedReservoirExtension.presentation P Prod.fst).graph.uniform E hE]
    decide)
  let v₀ : V := ix (a ⟨u₀,hu₀⟩).val
  let f : Kinds × Fin 3 → Kinds × V := fun b =>
    (b.1, if hb : Sum.inr (Sum.inr b) ∈ E then ix (a ⟨_,hb⟩).val else v₀)
  have hf (b : Kinds × Fin 3) : (f b).1 = b.1 := rfl
  have hf₂ (b : Kinds × Fin 3) (hb : Sum.inr (Sum.inr b) ∈ E) :
      (f b).2 = ix (a ⟨Sum.inr (Sum.inr b),hb⟩).val := by
    dsimp only [f]
    split
    · rfl
    · contradiction
  have hm (u : E) : Sum.map (id : Roots → Roots) (Sum.map (id : Data → Data) f) u.val =
      realize (θ (a u).val) (ix (a u).val) := by
    rw [← ha u]
    rcases u with ⟨r | (d | b),hu⟩ <;> simp [role,realize,f,hu]
  have hi : Set.InjOn (Sum.map (id : Roots → Roots) (Sum.map (id : Data → Data) f))
      (↑E : Set (Actual Roots Data Kinds (Fin 3))) := by
    intro x hx y hy hxy
    rcases x with r | (d | x) <;> rcases y with s | (e | y) <;>
      simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl] at hxy ⊢
    · exact hxy
    · exact hxy
    · have hind : ix (a ⟨Sum.inr (Sum.inr x),hx⟩).val =
          ix (a ⟨Sum.inr (Sum.inr y),hy⟩).val := by
        exact (hf₂ x hx).symm.trans
          ((congrArg (fun z : Kinds × V => z.2) hxy).trans (hf₂ y hy))
      have hk : x.1 = y.1 := congrArg (fun z : Kinds × V => z.1) hxy
      have hrole : θ (a ⟨Sum.inr (Sum.inr x),hx⟩).val =
          θ (a ⟨Sum.inr (Sum.inr y),hy⟩).val := by
        rw [← ha _,← ha _]
        exact congrArg (fun k : Kinds => (Sum.inr (Sum.inr k) : Coord Roots Data Kinds)) hk
      have haa := hix (Prod.ext hrole hind)
      exact Sum.inr.inj (Sum.inr.inj
        (congrArg Subtype.val (a.injective (Subtype.ext haa))))
  have ht := SaturatedReservoirExtension.graph_edge_map P Prod.fst Prod.fst f hf E hE hi
  have himage : E.image (Sum.map id (Sum.map id f)) = e.image (fun v => realize (θ v) (ix v)) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(a ⟨u,hu⟩).val,(a ⟨u,hu⟩).property,(hm ⟨u,hu⟩).symm⟩
    · rintro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u,hu⟩ := a.surjective ⟨v,hv⟩
      refine Finset.mem_image.mpr ⟨u.val,u.property,?_⟩
      simpa only [hu] using hm u
  rwa [himage] at ht

theorem graph_eq_pattern (P : SaturatedPresentation S Data Components)
    (θ : W → Coord Roots Data Kinds) (ix : W → V)
    (hix : Function.Injective (fun w => (θ w,ix w))) :
    (SaturatedReservoirExtension.presentation P (Prod.fst : Kinds × V → Kinds)).graph.inverseImage
      (fun v => realize (θ v) (ix v)) = (pattern P).graph θ := by
  classical
  ext e
  rw [RGraph.mem_inverseImage,FiniteRolePattern.mem_graph]
  constructor
  · rintro ⟨hc,he⟩
    have hi : Set.InjOn (fun v => realize (θ v) (ix v)) (↑e : Set W) :=
      Finset.injOn_of_card_image_eq
        (((SaturatedReservoirExtension.presentation P Prod.fst).graph.uniform _ he).trans hc.symm)
    have hm := edge_pattern P _ he
    rw [Finset.image_val_of_injOn hi,Multiset.map_map] at hm
    simpa only [Function.comp_def,role_realize] using And.intro hc hm
  · rintro ⟨hc,he⟩
    obtain ⟨E,hE,hmap⟩ := Finset.mem_image.mp he
    obtain ⟨a,ha⟩ := FiniteRolePattern.exists_equiv_of_map_eq E e role θ hmap
    exact ⟨hc,edge_of_role_equiv P E hE e θ ix hix a ha⟩

end TuranUniversality.StructuralThree.CompletedRolePattern
