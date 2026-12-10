module

public import TuranUniversality.StructuralThree.TimeStars
public import TuranUniversality.StructuralThree.MatchingComposition

@[expose] public section

/-! # Constructing the actual two-leaf time star forest

Two finite partial matchings attach horizontal and output leaves to their
centers. Each center supplies one component, and each unmatched leaf supplies
one isolated component. This constructs both real partitions of `StarForest`
and identifies its recorded pairs and physical defect by exact equalities.
-/

namespace TuranUniversality.StructuralThree.TwoLeafTime

open Weighted
open scoped BigOperators

universe u
variable {Data : Type u} [DecidableEq Data]

set_option backward.isDefEq.respectTransparency false

/-- The actual leaves of one center in one of the two indexed matchings. -/
def fiber {X Y : Finset Data} (P : PartialMatching X Y) (c : Data) : Finset Data :=
  Y.filter fun a => (c, a) ∈ P.pairs

@[simp] theorem mem_fiber {X Y : Finset Data} (P : PartialMatching X Y) (c a : Data) :
    a ∈ fiber P c ↔ (c, a) ∈ P.pairs := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · exact fun h => Finset.mem_filter.mpr ⟨P.right_mem _ h, h⟩

theorem fiber_subset {X Y : Finset Data} (P : PartialMatching X Y) (c : Data) :
    fiber P c ⊆ Y := Finset.filter_subset _ _

theorem fiber_subset_matched {X Y : Finset Data} (P : PartialMatching X Y) (c : Data) :
    fiber P c ⊆ P.rightMatched := by
  intro a ha
  exact Finset.mem_image.mpr ⟨(c, a), (mem_fiber P c a).mp ha, rfl⟩

theorem fiber_card_le_one {X Y : Finset Data} (P : PartialMatching X Y) (c : Data) :
    (fiber P c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact congrArg Prod.snd (P.left_injective ((mem_fiber P c a).mp ha)
    ((mem_fiber P c b).mp hb) rfl)

theorem fiber_index_unique {X Y : Finset Data} (P : PartialMatching X Y)
    {c d a : Data} (hc : a ∈ fiber P c) (hd : a ∈ fiber P d) : c = d :=
  congrArg Prod.fst (P.right_injective ((mem_fiber P c a).mp hc)
    ((mem_fiber P d a).mp hd) rfl)

theorem fiber_eq_singleton {X Y : Finset Data} (P : PartialMatching X Y)
    {c a : Data} (h : (c, a) ∈ P.pairs) : fiber P c = {a} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  exact ⟨(mem_fiber P c a).mpr h, fun b hb => congrArg Prod.snd
    (P.left_injective ((mem_fiber P c b).mp hb) h rfl)⟩

/-- A fiber mass is the reverse matching's exact zero extension. -/
theorem fiber_mass {X Y : Finset Data} (P : PartialMatching X Y) (x : Data → ℝ) (c : Data) :
    (∑ a ∈ fiber P c, x a) = P.reverse.liftWeight x c := by
  by_cases hp : ∃ a, (c, a) ∈ P.pairs
  · obtain ⟨a, ha⟩ := hp
    rw [fiber_eq_singleton P ha, Finset.sum_singleton,
      P.reverse.liftWeight_of_pair x ((P.mem_reverse c a).mpr ha)]
  · have hf : fiber P c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hp ⟨a, (mem_fiber P c a).mp ha⟩
    rw [hf, Finset.sum_empty, P.reverse.liftWeight_eq_zero]
    simpa only [PartialMatching.mem_reverse] using hp

/-- The two time incidences, with their actual finite disjoint domains. -/
structure System (Data : Type u) [DecidableEq Data] where
  X : Finset Data
  H : Finset Data
  B : Finset Data
  disjoint : Disjoint X (H ∪ B)
  leaves_disjoint : Disjoint H B
  TH : PartialMatching X H
  TB : PartialMatching X B

namespace System

variable (T : System Data)

/-- Center labels and actual isolated leaf labels. Empty domains require
no default data vertex and produce no spurious components. -/
abbrev Components := ↥T.X ⊕ (↥(T.H \ T.TH.rightMatched) ⊕ ↥(T.B \ T.TB.rightMatched))

def centerBlock : T.Components → Finset Data
  | .inl c => {c.val}
  | .inr _ => ∅

def leafBlock : T.Components → Finset Data
  | .inl c => fiber T.TH c.val ∪ fiber T.TB c.val
  | .inr (.inl h) => {h.val}
  | .inr (.inr b) => {b.val}

theorem centerBlock_index_unique {k l : T.Components} {a : Data}
    (hk : a ∈ T.centerBlock k) (hl : a ∈ T.centerBlock l) : k = l := by
  cases k with
  | inl c =>
      cases l with
      | inl d =>
          apply congrArg Sum.inl
          apply Subtype.ext
          exact (Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)
      | inr d => simp [centerBlock] at hl
  | inr c => simp [centerBlock] at hk

theorem centerBlock_subset (k : T.Components) : T.centerBlock k ⊆ T.X := by
  cases k with
  | inl c => exact Finset.singleton_subset_iff.mpr c.property
  | inr c => exact Finset.empty_subset _

theorem centerBlock_cover : Finset.univ.biUnion T.centerBlock = T.X := by
  ext a
  constructor
  · intro ha
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ha
    exact T.centerBlock_subset k hk
  · intro ha
    exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨a, ha⟩, Finset.mem_univ _, by simp [centerBlock]⟩

theorem fibers_disjoint (c : Data) : Disjoint (fiber T.TH c) (fiber T.TB c) :=
  T.leaves_disjoint.mono (fiber_subset T.TH c) (fiber_subset T.TB c)

theorem leafBlock_subset (k : T.Components) : T.leafBlock k ⊆ T.H ∪ T.B := by
  cases k with
  | inl c => exact Finset.union_subset_union (fiber_subset T.TH c.val) (fiber_subset T.TB c.val)
  | inr q =>
      cases q with
      | inl h =>
          exact Finset.singleton_subset_iff.mpr
            (Finset.mem_union_left _ (Finset.mem_sdiff.mp h.property).1)
      | inr b =>
          exact Finset.singleton_subset_iff.mpr
            (Finset.mem_union_right _ (Finset.mem_sdiff.mp b.property).1)

private theorem center_leaf_unique {c d : T.X} {a : Data}
    (hc : a ∈ T.leafBlock (.inl c)) (hd : a ∈ T.leafBlock (.inl d)) : c = d := by
  rcases Finset.mem_union.mp hc with hc | hc <;>
    rcases Finset.mem_union.mp hd with hd | hd
  · exact Subtype.ext (fiber_index_unique T.TH hc hd)
  · exact False.elim (Finset.disjoint_left.mp T.leaves_disjoint
      (fiber_subset T.TH c.val hc) (fiber_subset T.TB d.val hd))
  · exact False.elim (Finset.disjoint_left.mp T.leaves_disjoint
      (fiber_subset T.TH d.val hd) (fiber_subset T.TB c.val hc))
  · exact Subtype.ext (fiber_index_unique T.TB hc hd)

private theorem center_ne_isolatedH {c : T.X} {h : ↥(T.H \ T.TH.rightMatched)} {a : Data}
    (hc : a ∈ T.leafBlock (.inl c)) (hh : a ∈ T.leafBlock (.inr (.inl h))) : False := by
  have heq : a = h.val := Finset.mem_singleton.mp hh
  rcases Finset.mem_union.mp hc with hc | hc
  · exact (Finset.mem_sdiff.mp h.property).2 (heq ▸ fiber_subset_matched T.TH c.val hc)
  · exact Finset.disjoint_left.mp T.leaves_disjoint (Finset.mem_sdiff.mp h.property).1
      (heq ▸ fiber_subset T.TB c.val hc)

private theorem center_ne_isolatedB {c : T.X} {b : ↥(T.B \ T.TB.rightMatched)} {a : Data}
    (hc : a ∈ T.leafBlock (.inl c)) (hb : a ∈ T.leafBlock (.inr (.inr b))) : False := by
  have heq : a = b.val := Finset.mem_singleton.mp hb
  rcases Finset.mem_union.mp hc with hc | hc
  · exact Finset.disjoint_left.mp T.leaves_disjoint (heq ▸ fiber_subset T.TH c.val hc)
      (Finset.mem_sdiff.mp b.property).1
  · exact (Finset.mem_sdiff.mp b.property).2 (heq ▸ fiber_subset_matched T.TB c.val hc)

theorem leafBlock_index_unique {k l : T.Components} {a : Data}
    (hk : a ∈ T.leafBlock k) (hl : a ∈ T.leafBlock l) : k = l := by
  cases k with
  | inl c =>
      cases l with
      | inl d => exact congrArg Sum.inl (T.center_leaf_unique hk hl)
      | inr q =>
          cases q with
          | inl h => exact (T.center_ne_isolatedH hk hl).elim
          | inr b => exact (T.center_ne_isolatedB hk hl).elim
  | inr q =>
      cases l with
      | inl c =>
          cases q with
          | inl h => exact (T.center_ne_isolatedH hl hk).elim
          | inr b => exact (T.center_ne_isolatedB hl hk).elim
      | inr r =>
          cases q with
          | inl h =>
              cases r with
              | inl h' =>
                  exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext
                    ((Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)))
              | inr b =>
                  have heq : h.val = b.val :=
                    (Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)
                  exact (Finset.disjoint_left.mp T.leaves_disjoint
                    (heq ▸ (Finset.mem_sdiff.mp h.property).1)
                    (Finset.mem_sdiff.mp b.property).1).elim
          | inr b =>
              cases r with
              | inl h =>
                  have heq : b.val = h.val :=
                    (Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)
                  exact (Finset.disjoint_left.mp T.leaves_disjoint
                    (Finset.mem_sdiff.mp h.property).1
                    (heq ▸ (Finset.mem_sdiff.mp b.property).1)).elim
              | inr b' =>
                  exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext
                    ((Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)))

theorem leafBlock_cover : Finset.univ.biUnion T.leafBlock = T.H ∪ T.B := by
  ext a
  constructor
  · intro ha
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ha
    exact T.leafBlock_subset k hk
  · intro ha
    rcases Finset.mem_union.mp ha with ha | ha
    · by_cases hm : a ∈ T.TH.rightMatched
      · obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hm
        have hpair : (p.1, a) ∈ T.TH.pairs := by simpa only [← hpa] using hp
        exact Finset.mem_biUnion.mpr ⟨.inl ⟨p.1, T.TH.left_mem p hp⟩, Finset.mem_univ _,
          Finset.mem_union_left _ ((mem_fiber T.TH p.1 a).mpr hpair)⟩
      · exact Finset.mem_biUnion.mpr
          ⟨.inr (.inl ⟨a, Finset.mem_sdiff.mpr ⟨ha, hm⟩⟩), Finset.mem_univ _, by simp [leafBlock]⟩
    · by_cases hm : a ∈ T.TB.rightMatched
      · obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hm
        have hpair : (p.1, a) ∈ T.TB.pairs := by simpa only [← hpa] using hp
        exact Finset.mem_biUnion.mpr ⟨.inl ⟨p.1, T.TB.left_mem p hp⟩, Finset.mem_univ _,
          Finset.mem_union_right _ ((mem_fiber T.TB p.1 a).mpr hpair)⟩
      · exact Finset.mem_biUnion.mpr
          ⟨.inr (.inr ⟨a, Finset.mem_sdiff.mpr ⟨ha, hm⟩⟩), Finset.mem_univ _, by simp [leafBlock]⟩

def centerPartition : TypePartition T.X T.Components where
  block := T.centerBlock
  disjoint := by
    intro k _ l _ hne
    exact Finset.disjoint_left.mpr (fun _ hk hl => hne (T.centerBlock_index_unique hk hl))
  cover := T.centerBlock_cover

def leafPartition : TypePartition (T.H ∪ T.B) T.Components where
  block := T.leafBlock
  disjoint := by
    intro k _ l _ hne
    exact Finset.disjoint_left.mpr (fun _ hk hl => hne (T.leafBlock_index_unique hk hl))
  cover := T.leafBlock_cover

/-- The existing physical star-forest object, built from the two actual
incidence matchings rather than supplied with its weighted identity. -/
def toStarForest : StarForest T.X (T.H ∪ T.B) T.Components where
  disjoint := T.disjoint
  centers := T.centerPartition
  leaves := T.leafPartition
  center_card := by
    intro k
    cases k <;> simp [centerPartition, centerBlock]
  centerless_leaf_card := by
    intro k hk
    cases k with
    | inl c => simp [centerPartition, centerBlock] at hk
    | inr q => cases q <;> simp [leafPartition, leafBlock]

theorem leaf_card_le_two (k : T.Components) : (T.toStarForest.leaves.block k).card ≤ 2 := by
  cases k with
  | inl c =>
      exact (Finset.card_union_le _ _).trans
        ((Nat.add_le_add (fiber_card_le_one T.TH c.val) (fiber_card_le_one T.TB c.val)).trans
          (by norm_num))
  | inr q => cases q <;> simp [toStarForest, leafPartition, leafBlock]

/-- No recorded relation is added or lost by the component construction. -/
theorem toStarForest_recorded : T.toStarForest.recorded = T.TH.pairs ∪ T.TB.pairs := by
  ext p
  rcases p with ⟨c, a⟩
  constructor
  · intro hp
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hc, ha⟩ := Finset.mem_product.mp hk
    cases k with
    | inl d =>
        have hcd : c = d.val := Finset.mem_singleton.mp hc
        change a ∈ fiber T.TH d.val ∪ fiber T.TB d.val at ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_union_left _ (hcd.symm ▸ (mem_fiber T.TH d.val a).mp ha)
        · exact Finset.mem_union_right _ (hcd.symm ▸ (mem_fiber T.TB d.val a).mp ha)
    | inr q => simp [toStarForest, centerPartition, centerBlock] at hc
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_biUnion.mpr ⟨.inl ⟨c, T.TH.left_mem _ hp⟩, Finset.mem_univ _,
        Finset.mem_product.mpr ⟨by simp [toStarForest, centerPartition, centerBlock],
          Finset.mem_union_left _ ((mem_fiber T.TH c a).mpr hp)⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨.inl ⟨c, T.TB.left_mem _ hp⟩, Finset.mem_univ _,
        Finset.mem_product.mpr ⟨by simp [toStarForest, centerPartition, centerBlock],
          Finset.mem_union_right _ ((mem_fiber T.TB c a).mpr hp)⟩⟩

@[simp] theorem center_mass (x : Data → ℝ) (c : T.X) :
    T.toStarForest.centers.mass x (.inl c) = x c.val := by
  simp [TypePartition.mass, toStarForest, centerPartition, centerBlock]

@[simp] theorem leaf_mass (x : Data → ℝ) (c : T.X) :
    T.toStarForest.leaves.mass x (.inl c) =
      T.TH.reverse.liftWeight x c.val + T.TB.reverse.liftWeight x c.val := by
  change (∑ a ∈ fiber T.TH c.val ∪ fiber T.TB c.val, x a) = _
  rw [Finset.sum_union (T.fibers_disjoint c.val), fiber_mass, fiber_mass]

@[simp] theorem isolatedH_center_mass (x : Data → ℝ) (h : ↥(T.H \ T.TH.rightMatched)) :
    T.toStarForest.centers.mass x (.inr (.inl h)) = 0 := by
  simp [TypePartition.mass, toStarForest, centerPartition, centerBlock]

@[simp] theorem isolatedH_leaf_mass (x : Data → ℝ) (h : ↥(T.H \ T.TH.rightMatched)) :
    T.toStarForest.leaves.mass x (.inr (.inl h)) = x h.val := by
  simp [TypePartition.mass, toStarForest, leafPartition, leafBlock]

@[simp] theorem isolatedB_center_mass (x : Data → ℝ) (b : ↥(T.B \ T.TB.rightMatched)) :
    T.toStarForest.centers.mass x (.inr (.inr b)) = 0 := by
  simp [TypePartition.mass, toStarForest, centerPartition, centerBlock]

@[simp] theorem isolatedB_leaf_mass (x : Data → ℝ) (b : ↥(T.B \ T.TB.rightMatched)) :
    T.toStarForest.leaves.mass x (.inr (.inr b)) = x b.val := by
  simp [TypePartition.mass, toStarForest, leafPartition, leafBlock]

/-- The explicit finite two-leaf time energy, using exact zero extensions
for missing leaf incidences and grounded squares for unmatched leaves. -/
def defect (x : Data → ℝ) : ℝ :=
  (∑ c ∈ T.X, (x c - T.TH.reverse.liftWeight x c - T.TB.reverse.liftWeight x c) ^ 2) +
    (∑ h ∈ T.H \ T.TH.rightMatched, (x h) ^ 2) +
    (∑ b ∈ T.B \ T.TB.rightMatched, (x b) ^ 2)

/-- The physical star-forest defect equals the explicit double-leaf
formula, for arbitrary signed weights and possibly empty domains. -/
theorem toStarForest_defect (x : Data → ℝ) : T.toStarForest.defect x = T.defect x := by
  unfold StarForest.defect
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [center_mass, leaf_mass, isolatedH_center_mass, isolatedH_leaf_mass,
    isolatedB_center_mass, isolatedB_leaf_mass, zero_sub, neg_sq, sub_add_eq_sub_sub]
  rw [Finset.sum_coe_sort T.X (fun c =>
      (x c - T.TH.reverse.liftWeight x c - T.TB.reverse.liftWeight x c) ^ 2),
    Finset.sum_coe_sort (T.H \ T.TH.rightMatched) (fun h => (x h) ^ 2),
    Finset.sum_coe_sort (T.B \ T.TB.rightMatched) (fun b => (x b) ^ 2)]
  unfold defect
  ring

theorem defect_nonneg (x : Data → ℝ) : 0 ≤ T.defect x := by
  rw [← T.toStarForest_defect]
  exact T.toStarForest.defect_nonneg x

end System

end TuranUniversality.StructuralThree.TwoLeafTime
