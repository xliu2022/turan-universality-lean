module

public import TuranUniversality.StructuralThree.SaturatedReservoirExtension
public import TuranUniversality.StructuralThree.ModulePairSemantics

@[expose] public section

/-! # Actual reservoir pair links depend only on types and core positions -/

namespace TuranUniversality.StructuralThree

open Weighted

set_option backward.isDefEq.respectTransparency false

universe u v w t t'

namespace ModuleData

variable {Data : Type u} {Kinds : Type v}
  [Fintype Data] [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds]

theorem outside_pair_kind_iff (M : ModuleData Kinds) (kind : Data → Kinds)
    {a b : Data} (hab : a ≠ b) :
    {a,b} ∈ M.outsidePairs (typePartition kind) ↔
      kind a ≠ kind b ∧
        ¬ (kind a ∈ M.leftTypes ∪ M.rightTypes ∧ kind b ∈ M.leftTypes ∪ M.rightTypes) := by
  rw [outsidePairs,Finset.mem_sdiff,WeightedPairSemantics.cross_pair_iff _ hab,
    pair_mem_powersetCard_iff hab]
  simp [typePartition,domain,leftVertices,rightVertices,ne_comm]

end ModuleData

namespace SaturatedReservoirExtension

variable {Data : Type u} {Kinds : Type v} {Components : Type w}
  {Extra : Type t} {Extra' : Type t'}
  [Fintype Data] [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Components] [Fintype Extra] [DecidableEq Extra]
  [Fintype Extra'] [DecidableEq Extra']
  (kind : Data → Kinds) (extraKind : Extra → Kinds)
  (M : ModuleData Kinds) (R : ModuleRelation M (typePartition kind) Components)

theorem relation_coLeaves_iff_of_ne (a b : Data ⊕ Extra) (hab : a ≠ b) :
    (relation kind extraKind M R).coLeaves a b ↔
      ∃ x y : Data, a = .inl x ∧ b = .inl y ∧ R.coLeaves x y := by
  constructor
  · intro h
    cases R with
    | matching D => exact h.elim
    | time T =>
      obtain ⟨k,ha,hb⟩ := h
      cases k with
      | inl c =>
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
        exact ⟨x,y,rfl,rfl,c,hx,hy⟩
      | inr c =>
        change a ∈ (if c ∈ M.rightVertices (typePartition extraKind) then {Sum.inr c} else ∅) at ha
        change b ∈ (if c ∈ M.rightVertices (typePartition extraKind) then {Sum.inr c} else ∅) at hb
        split_ifs at ha hb with hc
        · exact False.elim (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
        · exact False.elim (Finset.notMem_empty a ha)
  · rintro ⟨x,y,rfl,rfl,hxy⟩
    exact relation_coLeaves_inl kind extraKind M R x y hxy

theorem relation_incidence_map_iff (extraKind' : Extra' → Kinds) (f : Extra → Extra')
    (a b : Data ⊕ Extra) :
    (Sum.map id f a,Sum.map id f b) ∈ (relation kind extraKind' M R).incidence ↔
      (a,b) ∈ (relation kind extraKind M R).incidence := by
  rw [relation_incidence,relation_incidence]
  cases a <;> cases b <;> simp

theorem relation_coLeaves_map_iff (extraKind' : Extra' → Kinds) (f : Extra → Extra')
    (a b : Data ⊕ Extra) (hab : a ≠ b) (hmap : Sum.map id f a ≠ Sum.map id f b) :
    (relation kind extraKind' M R).coLeaves (Sum.map id f a) (Sum.map id f b) ↔
      (relation kind extraKind M R).coLeaves a b := by
  rw [relation_coLeaves_iff_of_ne _ _ _ _ _ _ hmap,
    relation_coLeaves_iff_of_ne _ _ _ _ _ _ hab]
  cases a <;> cases b <;> simp

theorem relation_link_map_iff (extraKind' : Extra' → Kinds) (f : Extra → Extra')
    (hf : ∀ a, extraKind' (f a) = extraKind a)
    (a b : Data ⊕ Extra) (hab : a ≠ b) (hmap : Sum.map id f a ≠ Sum.map id f b) :
    {Sum.map id f a,Sum.map id f b} ∈ (relation kind extraKind' M R).link ↔
      {a,b} ∈ (relation kind extraKind M R).link := by
  have hk (v : Data ⊕ Extra) : Sum.elim kind extraKind' (Sum.map id f v) =
      Sum.elim kind extraKind v := by
    cases v with
    | inl d => rfl
    | inr e => exact hf e
  rw [ModuleRelation.link_pair_iff _ hmap,ModuleRelation.link_pair_iff _ hab,
    M.outside_pair_kind_iff _ hmap,M.outside_pair_kind_iff _ hab,
    relation_incidence_map_iff kind extraKind M R extraKind' f a b,
    relation_incidence_map_iff kind extraKind M R extraKind' f b a,
    relation_coLeaves_map_iff kind extraKind M R extraKind' f a b hab hmap]
  simp only [ModuleData.leftVertices,ModuleData.rightVertices,mem_verticesOfTypes,
    mem_typePartition]
  simp only [hk]

end SaturatedReservoirExtension

end TuranUniversality.StructuralThree
