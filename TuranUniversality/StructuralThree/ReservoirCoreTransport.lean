module

public import TuranUniversality.StructuralThree.SaturatedIncidenceTransport
public import TuranUniversality.StructuralThree.CompletedRolePattern

@[expose] public section

/-! # Core incidence isomorphisms preserve every reservoir realization

Reservoir vertices keep their actual type and their index.  Thus a
root-fixed core isomorphism transports both finite physical extensions
and the full multiset role pattern on an arbitrary carrier.
-/

namespace TuranUniversality.StructuralThree.ReservoirCoreTransport

open Weighted CompletedProfile CompletedRolePattern

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u v w t t' c c' a d
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  {Data : Type t} {Data' : Type t'} {Components : Type c} {Components' : Type c'}
  [Fintype Data] [DecidableEq Data] [Fintype Data'] [DecidableEq Data']
  [Fintype Components] [Fintype Components'] {S : ScalarData Roots Kinds Modules}
  (P : SaturatedPresentation S Data Components) (Q : SaturatedPresentation S Data' Components')
  (f : Data ≃ Data') (hk : ∀ a,Q.kind (f a) = P.kind a)
  (hinc : ∀ e a b,(f a,f b) ∈ (Q.relation e).incidence ↔ (a,b) ∈ (P.relation e).incidence)
  {Extra : Type a} [Fintype Extra] [DecidableEq Extra] (k : Extra → Kinds)

include hk in
theorem kind_map (a : Data ⊕ Extra) :
    (SaturatedReservoirExtension.presentation Q k).kind (Sum.map f id a) =
      (SaturatedReservoirExtension.presentation P k).kind a := by
  cases a with
  | inl a => exact hk a
  | inr a => rfl

include hinc in
theorem incidence_map_iff (e : Modules) (a b : Data ⊕ Extra) :
    (Sum.map f id a,Sum.map f id b) ∈
        ((SaturatedReservoirExtension.presentation Q k).relation e).incidence ↔
      (a,b) ∈ ((SaturatedReservoirExtension.presentation P k).relation e).incidence := by
  simp only [SaturatedReservoirExtension.incidence_iff]
  cases a <;> cases b <;> simp [hinc]

include hk hinc in
theorem graph_edge_map_iff (E : Finset (Roots ⊕ (Data ⊕ Extra))) :
    E.image (Sum.map id (Sum.map f id)) ∈ (SaturatedReservoirExtension.presentation Q k).graph.edges ↔
      E ∈ (SaturatedReservoirExtension.presentation P k).graph.edges :=
  SaturatedIncidenceTransport.graph_edge_map_iff
    (SaturatedReservoirExtension.presentation P k) (SaturatedReservoirExtension.presentation Q k)
    (Equiv.sumCongr f (Equiv.refl Extra)) (kind_map P Q f hk k)
    (incidence_map_iff P Q f hinc k) rfl rfl E

include hk hinc in
theorem graph_inverseImage :
    (SaturatedReservoirExtension.presentation Q k).graph.inverseImage (Sum.map id (Sum.map f id)) =
      (SaturatedReservoirExtension.presentation P k).graph := by
  ext E
  rw [RGraph.mem_inverseImage,graph_edge_map_iff P Q f hk hinc k]
  exact ⟨And.right,fun h => ⟨(SaturatedReservoirExtension.presentation P k).graph.uniform E h,h⟩⟩

def roleEquiv : Coord Roots Data Kinds ≃ Coord Roots Data' Kinds :=
  Equiv.sumCongr (Equiv.refl Roots) (Equiv.sumCongr f (Equiv.refl Kinds))

variable {V : Type d} [Fintype V] [DecidableEq V] [Fintype Modules] [DecidableEq Modules]

include hk hinc in
theorem pattern_graph_eq (ρ : V → Coord Roots Data Kinds) :
    (pattern Q).graph (roleEquiv (Roots := Roots) (Kinds := Kinds) f ∘ ρ) = (pattern P).graph ρ := by
  let g : Actual Roots Data Kinds V → Actual Roots Data' Kinds V := Sum.map id (Sum.map f id)
  have he (v : V) : g (realize (ρ v) v) = realize (roleEquiv f (ρ v)) v := by
    rcases h : ρ v with r | (d | k) <;> rfl
  rw [← graph_eq_pattern Q (roleEquiv f ∘ ρ) id (fun a b h => congrArg Prod.snd h),
    ← graph_eq_pattern P ρ id (fun a b h => congrArg Prod.snd h)]
  ext E
  simp only [RGraph.mem_inverseImage,id_eq,Function.comp_apply]
  have hm := graph_edge_map_iff P Q f hk hinc (Prod.fst : Kinds × V → Kinds)
    (E.image (fun v => realize (ρ v) v))
  have hi : (E.image (fun v => realize (ρ v) v)).image g =
      E.image (fun v => realize (roleEquiv f (ρ v)) v) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact he v
  rw [show (Sum.map (id : Roots → Roots) (Sum.map f (id : Kinds × V → Kinds × V))) = g from rfl,hi] at hm
  exact and_congr_right (fun _ => hm)

end TuranUniversality.StructuralThree.ReservoirCoreTransport
