module

public import TuranUniversality.StructuralThree.ReservoirTypeTransport
public import TuranUniversality.Density.FiniteProfiles

@[expose] public section

/-! # The baseline as a fixed finite multiset role pattern -/

namespace TuranUniversality.StructuralThree.ReservoirRolePattern

open Weighted ReservoirTypeTransport

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules V W : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def role : Roots ⊕ (Kinds × V) → Roots ⊕ Kinds := Sum.map id Prod.fst

def realize (a : Roots ⊕ Kinds) (v : V) : Roots ⊕ (Kinds × V) :=
  match a with
  | .inl r => .inl r
  | .inr k => .inr (k,v)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype V] [DecidableEq V] in
@[simp] theorem role_realize (a : Roots ⊕ Kinds) (v : V) : role (realize a v) = a := by
  cases a <;> rfl

def pattern (S : ScalarData Roots Kinds Modules) : FiniteRolePattern (Roots ⊕ Kinds) 3 where
  edges := (graph S (Fin 3)).edges.image (fun e => e.val.map role)
  uniform := by
    intro m hm
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hm
    rw [Multiset.card_map]
    change E.card = 3
    exact (graph S (Fin 3)).uniform E hE

omit [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem role_map (f : Kinds × V → Kinds × W) (hf : ∀ a, (f a).1 = a.1)
    (v : Roots ⊕ (Kinds × V)) : role (Sum.map id f v) = role v := by
  cases v with
  | inl r => rfl
  | inr a => exact congrArg Sum.inr (hf a)

theorem edge_pattern (S : ScalarData Roots Kinds Modules)
    (E : Finset (Roots ⊕ (Kinds × V))) (hE : E ∈ (graph S V).edges) :
    E.val.map role ∈ (pattern S).edges := by
  classical
  have hc : Fintype.card E = Fintype.card (Fin 3) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using (graph S V).uniform E hE
  let ix : E ≃ Fin 3 := Fintype.equivOfCardEq hc
  let f : Kinds × V → Kinds × Fin 3 := fun a =>
    (a.1, if ha : Sum.inr a ∈ E then ix ⟨_,ha⟩ else 0)
  have hf (a : Kinds × V) : (f a).1 = a.1 := rfl
  have hf₂ (a : Kinds × V) (ha : Sum.inr a ∈ E) : (f a).2 = ix ⟨Sum.inr a,ha⟩ := by
    dsimp only [f]
    split
    · rfl
    · contradiction
  have hi : Set.InjOn (Sum.map (id : Roots → Roots) f) (↑E : Set (Roots ⊕ (Kinds × V))) := by
    intro a ha b hb hab
    cases a <;> cases b <;>
      simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl] at hab ⊢
    · exact hab
    · rename_i a b
      have hh := (hf₂ a ha).symm.trans
        ((congrArg (fun z : Kinds × Fin 3 => z.2) hab).trans (hf₂ b hb))
      exact Sum.inr.inj (congrArg Subtype.val (ix.injective hh))
  have hm := graph_edge_map S f hf E hE hi
  refine Finset.mem_image.mpr ⟨E.image (Sum.map id f),hm,?_⟩
  rw [Finset.image_val_of_injOn hi,Multiset.map_map]
  exact Multiset.map_congr rfl (fun a _ => role_map f hf a)

omit [Fintype W] [DecidableEq W] in
theorem edge_of_role_equiv (S : ScalarData Roots Kinds Modules)
    (E : Finset (Roots ⊕ (Kinds × Fin 3))) (hE : E ∈ (graph S (Fin 3)).edges)
    (e : Finset W) (θ : W → Roots ⊕ Kinds) (ix : W → V)
    (hix : Function.Injective (fun w => (θ w,ix w)))
    (a : E ≃ e) (ha : ∀ u, role u.val = θ (a u).val) :
    e.image (fun v => realize (θ v) (ix v)) ∈ (graph S V).edges := by
  classical
  obtain ⟨u₀,hu₀⟩ : E.Nonempty := Finset.card_pos.mp (by rw [(graph S (Fin 3)).uniform E hE]; decide)
  let v₀ : V := ix (a ⟨u₀,hu₀⟩).val
  let f : Kinds × Fin 3 → Kinds × V := fun b =>
    (b.1, if hb : Sum.inr b ∈ E then ix (a ⟨_,hb⟩).val else v₀)
  have hf (b : Kinds × Fin 3) : (f b).1 = b.1 := rfl
  have hf₂ (b : Kinds × Fin 3) (hb : Sum.inr b ∈ E) :
      (f b).2 = ix (a ⟨Sum.inr b,hb⟩).val := by
    dsimp only [f]
    split
    · rfl
    · contradiction
  have hm (u : E) : Sum.map (id : Roots → Roots) f u.val =
      realize (θ (a u).val) (ix (a u).val) := by
    rw [← ha u]
    rcases u with ⟨r | b,hu⟩ <;> simp [role,realize,f,hu]
  have hi : Set.InjOn (Sum.map (id : Roots → Roots) f)
      (↑E : Set (Roots ⊕ (Kinds × Fin 3))) := by
    intro x hx y hy hxy
    cases x <;> cases y <;>
      simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl] at hxy ⊢
    · exact hxy
    · rename_i x y
      have hind := (hf₂ x hx).symm.trans
        ((congrArg (fun z : Kinds × V => z.2) hxy).trans (hf₂ y hy))
      have hk : x.1 = y.1 := congrArg (fun z : Kinds × V => z.1) hxy
      have hrole : θ (a ⟨Sum.inr x,hx⟩).val = θ (a ⟨Sum.inr y,hy⟩).val := by
        rw [← ha _,← ha _]
        exact congrArg Sum.inr hk
      exact Sum.inr.inj (congrArg Subtype.val (a.injective (Subtype.ext (hix (Prod.ext hrole hind)))))
  have ht := graph_edge_map S f hf E hE hi
  have himage : E.image (Sum.map id f) = e.image (fun v => realize (θ v) (ix v)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(a ⟨u,hu⟩).val,(a ⟨u,hu⟩).property,(hm ⟨u,hu⟩).symm⟩
    · intro hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u,hu⟩ := a.surjective ⟨v,hv⟩
      exact Finset.mem_image.mpr ⟨u.val,u.property,by simpa only [hu] using hm u⟩
  rwa [himage] at ht

theorem graph_eq_pattern (S : ScalarData Roots Kinds Modules)
    (θ : W → Roots ⊕ Kinds) (ix : W → V)
    (hix : Function.Injective (fun w => (θ w,ix w))) :
    (graph S V).inverseImage (fun v => realize (θ v) (ix v)) = (pattern S).graph θ := by
  classical
  ext e
  rw [RGraph.mem_inverseImage,FiniteRolePattern.mem_graph]
  constructor
  · rintro ⟨hc,he⟩
    have hi : Set.InjOn (fun v => realize (θ v) (ix v)) (↑e : Set W) :=
      Finset.injOn_of_card_image_eq (((graph S V).uniform _ he).trans hc.symm)
    have hm := edge_pattern S _ he
    rw [Finset.image_val_of_injOn hi,Multiset.map_map] at hm
    simpa only [Function.comp_def,role_realize] using And.intro hc hm
  · rintro ⟨hc,he⟩
    obtain ⟨E,hE,hmap⟩ := Finset.mem_image.mp he
    obtain ⟨a,ha⟩ := FiniteRolePattern.exists_equiv_of_map_eq E e role θ hmap
    exact ⟨hc,edge_of_role_equiv S E hE e θ ix hix a ha⟩

end TuranUniversality.StructuralThree.ReservoirRolePattern
