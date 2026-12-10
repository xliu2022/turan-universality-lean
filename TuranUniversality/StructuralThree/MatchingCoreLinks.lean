module

public import TuranUniversality.Weighted.TypedLink

@[expose] public section

/-! # Completed links on the actual domains of a matching -/

namespace TuranUniversality.StructuralThree.MatchingCoreLinks

open scoped BigOperators
open Weighted

universe u
variable {Data : Type u} [DecidableEq Data] {X Y : Finset Data}

def core (M : PartialMatching X Y) : Finset (Finset Data) :=
  X.powersetCard 2 ∪ Y.powersetCard 2 ∪ unorderedPairs M.pairs

theorem core_subset (M : PartialMatching X Y) (hXY : Disjoint X Y) :
    core M ⊆ (X ∪ Y).powersetCard 2 := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_powersetCard.mpr ⟨hs.trans Finset.subset_union_left,hc⟩
    · obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_powersetCard.mpr ⟨hs.trans Finset.subset_union_right,hc⟩
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (M.left_mem _ hab),
        Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (M.right_mem _ hab))⟩,
       Finset.card_pair (pair_endpoints_ne hXY (M.left_mem _ hab) (M.right_mem _ hab))⟩

theorem core_weight (M : PartialMatching X Y) (hXY : Disjoint X Y) (x : Data → ℝ) :
    (∑ p ∈ core M, ∏ a ∈ p, x a) =
      ((∑ a ∈ X, x a)^2 + (∑ b ∈ Y, x b)^2 - M.defect x x)/2 := by
  have hAB : Disjoint (X.powersetCard 2) (Y.powersetCard 2) := by
    apply (Finset.disjoint_powersetCard_powersetCard _ _ 2).mpr
    rw [Finset.disjoint_iff_inter_eq_empty.mp hXY]
    simp
  have hAR : Disjoint (X.powersetCard 2) (unorderedPairs M.pairs) := by
    apply Finset.disjoint_left.mpr
    intro p hp hR
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hR
    exact Finset.disjoint_left.mp hXY
      ((Finset.mem_powersetCard.mp hp).1 (by simp)) (M.right_mem _ hab)
  have hBR : Disjoint (Y.powersetCard 2) (unorderedPairs M.pairs) := by
    apply Finset.disjoint_left.mpr
    intro p hp hR
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hR
    exact Finset.disjoint_left.mp hXY (M.left_mem _ hab)
      ((Finset.mem_powersetCard.mp hp).1 (by simp))
  rw [core, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAR,hBR⟩),
    Finset.sum_union hAB, unorderedPairs_weight hXY M.pairs
      (fun p hp => Finset.mem_product.mpr ⟨M.left_mem p hp,M.right_mem p hp⟩)]
  change elementary X x 2 + elementary Y x 2 + M.weight x x = _
  have hX := elementary_second_identity X x
  have hY := elementary_second_identity Y x
  have hD := M.defect_identity x x
  linarith

/-- A symmetric actual relation belongs to this completed link if its
cross-domain pairs are exactly the given matching pairs. -/
theorem pair_mem_core (M : PartialMatching X Y) (R : Data → Data → Prop)
    (hR : ∀ a b, R a b → R b a)
    (hcross : ∀ a ∈ X, ∀ b ∈ Y, R a b → (a,b) ∈ M.pairs)
    {a b : Data} (ha : a ∈ X ∪ Y) (hb : b ∈ X ∪ Y) (hne : a ≠ b) (hab : R a b) :
    {a,b} ∈ core M := by
  change {a,b} ∈ X.powersetCard 2 ∪ Y.powersetCard 2 ∪ unorderedPairs M.pairs
  rcases Finset.mem_union.mp ha with ha | ha
  all_goals rcases Finset.mem_union.mp hb with hb | hb
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,Finset.card_pair hne⟩))
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a,b),hcross a ha b hb hab,rfl⟩)
  · apply Finset.mem_union_right
    have hp : {b,a} ∈ unorderedPairs M.pairs :=
      Finset.mem_image.mpr ⟨(b,a),hcross b hb a ha (hR a b hab),rfl⟩
    simpa only [Finset.pair_comm] using hp
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,Finset.card_pair hne⟩))

end TuranUniversality.StructuralThree.MatchingCoreLinks
