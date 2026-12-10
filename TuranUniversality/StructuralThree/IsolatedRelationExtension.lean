module

public import TuranUniversality.StructuralThree.PhysicalScore

/-!
# Extending actual physical relations by isolated reservoir vertices

The old matching pairs and old star components are retained literally.
Each new star-domain vertex has its own component.  The added defect is
exactly the sum of squared weights of the added domain vertices.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.IsolatedRelationExtension

open Weighted
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
  [DecidableEq A] [DecidableEq B] [Fintype B] [Fintype C]

def pairEmbedding : A × A ↪ (A ⊕ B) × (A ⊕ B) where
  toFun p := (Sum.inl p.1, Sum.inl p.2)
  inj' := by
    intro a b h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))

def matching {X Y : Finset A} (D : PartialMatching X Y) (U V : Finset B) :
    PartialMatching (X.disjSum U) (Y.disjSum V) where
  pairs := D.pairs.map pairEmbedding
  left_mem := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr (D.left_mem q hq)
  right_mem := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.inl_mem_disjSum.mpr (D.right_mem q hq)
  left_injective := by
    intro p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    exact congrArg pairEmbedding (D.left_injective hp' hq' (Sum.inl.inj hpq))
  right_injective := by
    intro p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    exact congrArg pairEmbedding (D.right_injective hp' hq' (Sum.inl.inj hpq))

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
@[simp] theorem matching_pairs {X Y : Finset A} (D : PartialMatching X Y) (U V : Finset B)
    (a b : A) : (Sum.inl a, Sum.inl b) ∈ (matching D U V).pairs ↔ (a, b) ∈ D.pairs := by
  simp [matching, pairEmbedding, Prod.ext_iff]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem matching_pair_iff {X Y : Finset A} (D : PartialMatching X Y) (U V : Finset B)
    (a b : A ⊕ B) : (a, b) ∈ (matching D U V).pairs ↔
      ∃ x y : A, a = .inl x ∧ b = .inl y ∧ (x, y) ∈ D.pairs := by
  simp only [matching, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    exact ⟨x, y, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm, hxy⟩
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact ⟨(x, y), h, rfl⟩

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem matching_weight {X Y : Finset A} (D : PartialMatching X Y) (U V : Finset B)
    (x : A → ℝ) (y : B → ℝ) :
    (matching D U V).weight (Sum.elim x y) (Sum.elim x y) = D.weight x x := by
  simp only [PartialMatching.weight, matching, Finset.sum_map]
  rfl

omit [Fintype B] in
theorem matching_defect {X Y : Finset A} (D : PartialMatching X Y) (U V : Finset B)
    (x : A → ℝ) (y : B → ℝ) :
    (matching D U V).defect (Sum.elim x y) (Sum.elim x y) =
      D.defect x x + (∑ b ∈ U, (y b)^2) + ∑ b ∈ V, (y b)^2 := by
  rw [PartialMatching.defect_identity, D.defect_identity, matching_weight]
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]
  ring

def partition {X : Finset A} (P : TypePartition X C) (U : Finset B) :
    TypePartition (X.disjSum U) (C ⊕ B) where
  block k := match k with
    | .inl c => (P.block c).map Function.Embedding.inl
    | .inr b => if b ∈ U then {Sum.inr b} else ∅
  disjoint := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        have ha' : a ∈ P.block j := by simpa using hj
        exact Finset.disjoint_left.mp (P.disjoint (Set.mem_univ _) (Set.mem_univ _)
          (fun h => hij (congrArg Sum.inl h))) ha ha'
      | inr b =>
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        change Sum.inl a ∈ (if b ∈ U then {Sum.inr b} else ∅) at hj
        split_ifs at hj <;> simp at hj
    | inr a =>
      cases j with
      | inl j =>
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
        change Sum.inl b ∈ (if a ∈ U then {Sum.inr a} else ∅) at hi
        split_ifs at hi <;> simp at hi
      | inr b =>
        change v ∈ (if a ∈ U then {Sum.inr a} else ∅) at hi
        change v ∈ (if b ∈ U then {Sum.inr b} else ∅) at hj
        split_ifs at hi hj <;> simp_all
  cover := by
    have hc : ∀ a : A, a ∈ X ↔ ∃ c, a ∈ P.block c := by
      intro a
      constructor
      · intro h
        have h' : a ∈ Finset.univ.biUnion P.block := by simpa only [P.cover] using h
        simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using h'
      · rintro ⟨c, h⟩
        exact P.block_subset c h
    ext v
    cases v with
    | inl a =>
      constructor
      · intro h
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
        cases k with
        | inl c =>
          exact Finset.inl_mem_disjSum.mpr (P.block_subset c (by simpa using hk))
        | inr b =>
          change Sum.inl a ∈ (if b ∈ U then {Sum.inr b} else ∅) at hk
          split_ifs at hk <;> simp at hk
      · intro h
        obtain ⟨c, hc⟩ := (hc a).mp (Finset.inl_mem_disjSum.mp h)
        exact Finset.mem_biUnion.mpr ⟨Sum.inl c, Finset.mem_univ _,
          Finset.mem_map.mpr ⟨a, hc, rfl⟩⟩
    | inr b =>
      constructor
      · intro h
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
        cases k with
        | inl c => simp at hk
        | inr d =>
          change Sum.inr b ∈ (if d ∈ U then {Sum.inr d} else ∅) at hk
          split_ifs at hk with hd
          · have he : b = d := by simpa using hk
            exact Finset.inr_mem_disjSum.mpr (he ▸ hd)
          · simp at hk
      · intro h
        refine Finset.mem_biUnion.mpr ⟨Sum.inr b, Finset.mem_univ _, ?_⟩
        change Sum.inr b ∈ (if b ∈ U then {Sum.inr b} else ∅)
        simp [Finset.inr_mem_disjSum.mp h]

@[simp] theorem partition_block_inl {X : Finset A} (P : TypePartition X C) (U : Finset B)
    (c : C) : (partition P U).block (.inl c) = (P.block c).map Function.Embedding.inl := rfl

@[simp] theorem partition_block_inr {X : Finset A} (P : TypePartition X C) (U : Finset B)
    (b : B) : (partition P U).block (.inr b) = if b ∈ U then {Sum.inr b} else ∅ := rfl

@[simp] theorem partition_mass_inl {X : Finset A} (P : TypePartition X C) (U : Finset B)
    (x : A → ℝ) (y : B → ℝ) (c : C) :
    (partition P U).mass (Sum.elim x y) (.inl c) = P.mass x c := by
  simp [TypePartition.mass]

@[simp] theorem partition_mass_inr {X : Finset A} (P : TypePartition X C) (U : Finset B)
    (x : A → ℝ) (y : B → ℝ) (b : B) :
    (partition P U).mass (Sum.elim x y) (.inr b) = if b ∈ U then y b else 0 := by
  unfold TypePartition.mass
  rw [partition_block_inr]
  split_ifs <;> simp

def stars {X Y : Finset A} (S : StarForest X Y C) (U V : Finset B) (hUV : Disjoint U V) :
    StarForest (X.disjSum U) (Y.disjSum V) (C ⊕ B) where
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    cases v with
    | inl a =>
        exact Finset.disjoint_left.mp S.disjoint
          (Finset.inl_mem_disjSum.mp hv) (Finset.inl_mem_disjSum.mp hw)
    | inr b =>
        exact Finset.disjoint_left.mp hUV
          (Finset.inr_mem_disjSum.mp hv) (Finset.inr_mem_disjSum.mp hw)
  centers := partition S.centers U
  leaves := partition S.leaves V
  center_card := by
    intro k
    cases k with
    | inl c => simpa using S.center_card c
    | inr b => simp only [partition_block_inr]; split_ifs <;> simp
  centerless_leaf_card := by
    intro k hk
    cases k with
    | inl c =>
        have hc : S.centers.block c = ∅ := by simpa using hk
        simpa using S.centerless_leaf_card c hc
    | inr b => simp only [partition_block_inr]; split_ifs <;> simp

theorem stars_recorded_iff {X Y : Finset A} (S : StarForest X Y C) (U V : Finset B)
    (hUV : Disjoint U V) (a b : A ⊕ B) :
    (a, b) ∈ (stars S U V hUV).recorded ↔
      ∃ x y : A, a = .inl x ∧ b = .inl y ∧ (x, y) ∈ S.recorded := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    cases k with
    | inl c =>
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
        exact ⟨x, y, rfl, rfl, Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ _, Finset.mem_product.mpr ⟨hx, hy⟩⟩⟩
    | inr z =>
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hk
        change a ∈ (if z ∈ U then {Sum.inr z} else ∅) at ha
        change b ∈ (if z ∈ V then {Sum.inr z} else ∅) at hb
        split_ifs at ha hb <;> simp_all
        exact (Finset.disjoint_left.mp hUV ‹z ∈ U› ‹z ∈ V›).elim
  · rintro ⟨x, y, rfl, rfl, h⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨Sum.inl c, Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_product.mp hc).1, rfl⟩,
        Finset.mem_map.mpr ⟨y, (Finset.mem_product.mp hc).2, rfl⟩⟩⟩

theorem stars_defect {X Y : Finset A} (S : StarForest X Y C) (U V : Finset B)
    (hUV : Disjoint U V) (x : A → ℝ) (y : B → ℝ) :
    (stars S U V hUV).defect (Sum.elim x y) =
      S.defect x + (∑ b ∈ U, (y b)^2) + ∑ b ∈ V, (y b)^2 := by
  have hpoint : ∀ b : B, ((if b ∈ U then y b else 0) - (if b ∈ V then y b else 0))^2 =
      (if b ∈ U then (y b)^2 else 0) + (if b ∈ V then (y b)^2 else 0) := by
    intro b
    by_cases hU : b ∈ U <;> by_cases hV : b ∈ V
    · exact (Finset.disjoint_left.mp hUV hU hV).elim
    all_goals simp [hU, hV]
  simp only [StarForest.defect, stars, Fintype.sum_sum_type, partition_mass_inl,
    partition_mass_inr, hpoint, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

end TuranUniversality.StructuralThree.IsolatedRelationExtension
