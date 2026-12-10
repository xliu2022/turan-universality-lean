module

public import TuranUniversality.StructuralThree.ReservoirPairTransport
public import TuranUniversality.StructuralThree.PhysicalIncidenceDegrees

@[expose] public section

/-! # The sparse incidence array determines every completed module link

Distinct co-leaves share a recorded center.  The centerless-component
axiom is essential here: it excludes an invisible pair of leaves.
Consequently types and the symmetric incidence bits determine the whole
matching or time link, including its completed same-side pairs.
-/

namespace TuranUniversality.StructuralThree

open Weighted PhysicalIncidenceDegrees

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w c c'

namespace ModuleRelation

variable {Data : Type u} [DecidableEq Data] {Kinds : Type v}
  [Fintype Kinds] [DecidableEq Kinds] {Components : Type c} [Fintype Components]
  {I : Finset Data} {M : ModuleData Kinds} {P : TypePartition I Kinds}

theorem coLeaves_iff_shared_incidence (R : ModuleRelation M P Components)
    {a b : Data} (hab : a ≠ b) :
    R.coLeaves a b ↔ ∃ c, (c,a) ∈ R.incidence ∧ (c,b) ∈ R.incidence := by
  cases R with
  | matching D =>
    constructor
    · exact False.elim
    · rintro ⟨c,hca,hcb⟩
      exact hab (congrArg Prod.snd (D.left_injective hca hcb rfl))
  | time T =>
    constructor
    · rintro ⟨k,ha,hb⟩
      have hc : (T.centers.block k).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro h
        exact hab ((Finset.card_le_one.mp (T.centerless_leaf_card k h)) a ha b hb)
      obtain ⟨c,hc⟩ := hc
      exact ⟨c,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_product.mpr ⟨hc,ha⟩⟩,
        Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_product.mpr ⟨hc,hb⟩⟩⟩
    · rintro ⟨c,hca,hcb⟩
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hca
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hcb
      obtain ⟨hck,ha⟩ := Finset.mem_product.mp hk
      obtain ⟨hcl,hb⟩ := Finset.mem_product.mp hl
      have hkl : k = l := by
        by_contra h
        exact Finset.disjoint_left.mp (T.centers.disjoint (Set.mem_univ _) (Set.mem_univ _) h) hck hcl
      exact ⟨k,ha,hkl ▸ hb⟩

variable [Fintype Data]

theorem incidence_iff_types_related (kind : Data → Kinds)
    (R : ModuleRelation M (typePartition kind) Components) (a b : Data) :
    (a,b) ∈ R.incidence ↔ kind a ∈ M.leftTypes ∧ kind b ∈ M.rightTypes ∧ Related R.incidence a b := by
  constructor
  · intro h
    have hp := Finset.mem_product.mp (R.incidence_subset h)
    exact ⟨by simpa [ModuleData.leftVertices] using hp.1,
      by simpa [ModuleData.rightVertices] using hp.2,Or.inl h⟩
  · rintro ⟨ha,hb,h | h⟩
    · exact h
    · have hleft : kind b ∈ M.leftTypes := by
        simpa [ModuleData.leftVertices] using (Finset.mem_product.mp (R.incidence_subset h)).1
      exact (Finset.disjoint_left.mp M.disjoint hleft hb).elim

variable {Data' : Type w} [Fintype Data'] [DecidableEq Data']
  {Components' : Type c'} [Fintype Components']

theorem incidence_map_iff_of_bits (kind : Data → Kinds) (kind' : Data' → Kinds)
    (R : ModuleRelation M (typePartition kind) Components)
    (R' : ModuleRelation M (typePartition kind') Components')
    (f : Data → Data') (hk : ∀ a,kind' (f a) = kind a)
    (hbit : ∀ a b,bit R'.incidence (f a) (f b) = bit R.incidence a b) (a b : Data) :
    (f a,f b) ∈ R'.incidence ↔ (a,b) ∈ R.incidence := by
  classical
  have hrel : Related R'.incidence (f a) (f b) ↔ Related R.incidence a b := by
    have he := hbit a b
    constructor <;> intro h <;> by_contra hn <;> simp [bit,h,hn] at he
  rw [incidence_iff_types_related kind' R',incidence_iff_types_related kind R,hk,hk,hrel]

theorem coLeaves_map_iff (kind : Data → Kinds) (kind' : Data' → Kinds)
    (R : ModuleRelation M (typePartition kind) Components)
    (R' : ModuleRelation M (typePartition kind') Components') (f : Data ≃ Data')
    (hinc : ∀ a b,(f a,f b) ∈ R'.incidence ↔ (a,b) ∈ R.incidence)
    (a b : Data) (hab : a ≠ b) : R'.coLeaves (f a) (f b) ↔ R.coLeaves a b := by
  rw [coLeaves_iff_shared_incidence R' (fun h => hab (f.injective h)),
    coLeaves_iff_shared_incidence R hab]
  constructor
  · rintro ⟨c,hca,hcb⟩
    obtain ⟨d,rfl⟩ := f.surjective c
    exact ⟨d,(hinc d a).mp hca,(hinc d b).mp hcb⟩
  · rintro ⟨c,hca,hcb⟩
    exact ⟨f c,(hinc c a).mpr hca,(hinc c b).mpr hcb⟩

theorem link_pair_map_iff (kind : Data → Kinds) (kind' : Data' → Kinds)
    (R : ModuleRelation M (typePartition kind) Components)
    (R' : ModuleRelation M (typePartition kind') Components') (f : Data ≃ Data')
    (hk : ∀ a,kind' (f a) = kind a)
    (hinc : ∀ a b,(f a,f b) ∈ R'.incidence ↔ (a,b) ∈ R.incidence)
    (a b : Data) (hab : a ≠ b) : {f a,f b} ∈ R'.link ↔ {a,b} ∈ R.link := by
  have hf : f a ≠ f b := fun h => hab (f.injective h)
  rw [link_pair_iff R' hf,link_pair_iff R hab,
    M.outside_pair_kind_iff kind' hf,M.outside_pair_kind_iff kind hab,
    coLeaves_map_iff kind kind' R R' f hinc a b hab,hinc,hinc]
  simp only [ModuleData.leftVertices,ModuleData.rightVertices,mem_verticesOfTypes,
    mem_typePartition,hk]

end ModuleRelation

end TuranUniversality.StructuralThree
