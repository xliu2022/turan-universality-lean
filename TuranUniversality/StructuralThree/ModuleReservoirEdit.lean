module

public import TuranUniversality.StructuralThree.ModuleRelations
public import TuranUniversality.StructuralThree.FiniteReservoirModel

@[expose] public section

/-! # Actual named-pair and co-leaf edit costs

These are estimates for the symmetric difference of finite link sets.
No scalar-score comparison is substituted for an edge-edit bound.
-/

namespace TuranUniversality.StructuralThree.ModuleReservoirEdit

open Weighted
open scoped BigOperators symmDiff

set_option backward.isDefEq.respectTransparency false

variable {Data Kinds Components : Type*} [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {I X Y : Finset Data}

def baseline (M : ModuleData Kinds) (P : TypePartition I Kinds) : Finset (Finset Data) :=
  M.outsidePairs P ∪ ((M.leftVertices P).powersetCard 2 ∪ (M.rightVertices P).powersetCard 2)

theorem matching_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) :
    M.matchedLink P D ∆ baseline M P ⊆ unorderedPairs D.pairs := by
  intro p hp
  simp only [ModuleData.matchedLink,ModuleData.link,ModuleData.matchingCore,baseline,
    Finset.mem_symmDiff,Finset.mem_union] at hp
  tauto

theorem time_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (T : StarForest (M.leftVertices P) (M.rightVertices P) Components) :
    M.timeLink P T ∆ baseline M P ⊆ T.recordedPairs ∪ T.leaves.withinPairs := by
  intro p hp
  simp only [ModuleData.timeLink,ModuleData.link,StarForest.pairs,TypePartition.crossPairs,
    baseline,Finset.mem_symmDiff,Finset.mem_union,Finset.mem_sdiff] at hp ⊢
  tauto

theorem sum_union_le (A B : Finset (Finset Data)) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ e ∈ A ∪ B, ∏ a ∈ e, x a) ≤ (∑ e ∈ A, ∏ a ∈ e, x a) + ∑ e ∈ B, ∏ a ∈ e, x a := by
  have he := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun e => ∏ a ∈ e, x a)
  have hn : 0 ≤ ∑ e ∈ A ∩ B, ∏ a ∈ e, x a :=
    Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun a _ => hx a))
  linarith

theorem matching_weight_le (D : PartialMatching X Y) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a ∈ Y, x a ≤ ω) :
    D.weight x x ≤ ω * ∑ a ∈ X, x a := by
  calc
    _ ≤ ∑ p ∈ D.pairs, ω*x p.1 := Finset.sum_le_sum (fun p hp => by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hy p.2 (D.right_mem p hp)) (hx p.1))
    _ = ω * ∑ a ∈ D.leftMatched, x a := by rw [← Finset.mul_sum,D.sum_leftMatched]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg D.leftMatched_subset (fun a _ _ => hx a)) hω

theorem partition_mass_le (P : TypePartition I Components) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a ∈ I, x a ≤ ω) (k : Components) (b : ℕ)
    (hb : (P.block k).card ≤ b) : P.mass x k ≤ b*ω := by
  calc
    _ ≤ ∑ _a ∈ P.block k, ω := Finset.sum_le_sum (fun a ha => hx a (P.block_subset k ha))
    _ = (P.block k).card*ω := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hω

theorem recorded_weight_le (T : StarForest X Y Components) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a) (hX : ∀ a ∈ X, x a ≤ ω) :
    (∑ e ∈ T.recordedPairs, ∏ a ∈ e, x a) ≤ ω * ∑ a ∈ Y, x a := by
  rw [T.recordedPairs_weight,← T.leaves.sum_blocks x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hc : T.centers.mass x k ≤ ω := by
    simpa using partition_mass_le T.centers x ω hω hX k 1 (T.center_card k)
  exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg (fun a _ => hx a))

theorem within_leaf_weight_le (T : StarForest X Y Components) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a) (hY : ∀ a ∈ Y, x a ≤ ω)
    (hleaf : ∀ k, (T.leaves.block k).card ≤ 2) :
    (∑ e ∈ T.leaves.withinPairs, ∏ a ∈ e, x a) ≤ ω * ∑ a ∈ Y, x a := by
  rw [T.leaves.within_weight,← T.leaves.sum_blocks x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hm := partition_mass_le T.leaves x ω hω hY k 2 (hleaf k)
  have hmn : 0 ≤ T.leaves.mass x k := Finset.sum_nonneg (fun a _ => hx a)
  have he := elementary_second_identity (T.leaves.block k) x
  have hs : 0 ≤ ∑ a ∈ T.leaves.block k, (x a)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change _ ≤ ω*T.leaves.mass x k
  change 2 * elementary (T.leaves.block k) x 2 = (T.leaves.mass x k)^2 - _ at he
  norm_num at hm
  nlinarith [mul_le_mul_of_nonneg_right hm hmn]

theorem matching_edit_le (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P))
    (x : Data → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a)
    (hY : ∀ a ∈ M.rightVertices P, x a ≤ ω) :
    (∑ e ∈ M.matchedLink P D ∆ baseline M P, ∏ a ∈ e, x a) ≤ ω * ∑ a ∈ I, x a := by
  calc
    _ ≤ ∑ e ∈ unorderedPairs D.pairs, ∏ a ∈ e, x a :=
      Finset.sum_le_sum_of_subset_of_nonneg (matching_subset M P D)
        (fun _ _ _ => Finset.prod_nonneg (fun a _ => hx a))
    _ = D.weight x x := unorderedPairs_weight (M.disjoint_left_right P) _
      (fun p hp => Finset.mem_product.mpr ⟨D.left_mem p hp,D.right_mem p hp⟩) x
    _ ≤ ω * ∑ a ∈ M.leftVertices P, x a := matching_weight_le D x ω hω hx hY
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (verticesOfTypes_subset P M.leftTypes)
        (fun a _ _ => hx a)) hω

theorem time_edit_le (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (T : StarForest (M.leftVertices P) (M.rightVertices P) Components)
    (x : Data → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a)
    (hX : ∀ a ∈ M.leftVertices P, x a ≤ ω)
    (hY : ∀ a ∈ M.rightVertices P, x a ≤ ω)
    (hleaf : ∀ k, (T.leaves.block k).card ≤ 2) :
    (∑ e ∈ M.timeLink P T ∆ baseline M P, ∏ a ∈ e, x a) ≤ 2*ω * ∑ a ∈ I, x a := by
  have hr := recorded_weight_le T x ω hω hx hX
  have hl := within_leaf_weight_le T x ω hω hx hY hleaf
  have hs : (∑ a ∈ M.rightVertices P, x a) ≤ ∑ a ∈ I, x a :=
    Finset.sum_le_sum_of_subset_of_nonneg (verticesOfTypes_subset P M.rightTypes)
      (fun a _ _ => hx a)
  have hu := sum_union_le T.recordedPairs T.leaves.withinPairs x hx
  have ht : (∑ e ∈ M.timeLink P T ∆ baseline M P, ∏ a ∈ e, x a) ≤
      ∑ e ∈ T.recordedPairs ∪ T.leaves.withinPairs, ∏ a ∈ e, x a :=
    Finset.sum_le_sum_of_subset_of_nonneg (time_subset M P T)
      (fun _ _ _ => Finset.prod_nonneg (fun a _ => hx a))
  nlinarith [mul_le_mul_of_nonneg_left hs hω]

end TuranUniversality.StructuralThree.ModuleReservoirEdit
