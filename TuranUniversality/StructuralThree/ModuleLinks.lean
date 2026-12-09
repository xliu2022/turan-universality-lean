module

public import TuranUniversality.StructuralThree.ModuleDomains

@[expose] public section

/-!
# Actual saturated links for ordinary matching modules

The permitted pairs are the outside different-type baseline, the two complete
side links, and the actual unordered matching pairs. The weighted identity is
proved from these finite sets and the present/missing-incidence matching defect.
It holds for arbitrary real weights, including empty domains and type classes.
-/

namespace TuranUniversality.StructuralThree.ModuleData

open scoped BigOperators
open Weighted

universe u v

variable {V : Type u} {Kinds : Type v} [DecidableEq V]
  [Fintype Kinds] [DecidableEq Kinds] {I : Finset V}

/-- The ordinary module's pairs inside its actual two-sided domain. -/
def matchingCore (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) : Finset (Finset V) :=
  ((M.leftVertices P).powersetCard 2 ∪ (M.rightVertices P).powersetCard 2) ∪
    unorderedPairs D.pairs

theorem matchingCore_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) :
    M.matchingCore P D ⊆ (M.domain P).powersetCard 2 := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_powersetCard.mpr ⟨hsub.trans Finset.subset_union_left, hcard⟩
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_powersetCard.mpr ⟨hsub.trans Finset.subset_union_right, hcard⟩
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
    have ha := D.left_mem (a, b) hab
    have hb := D.right_mem (a, b) hab
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, Finset.card_pair (pair_endpoints_ne (M.disjoint_left_right P) ha hb)⟩
    exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ ha,
      Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)⟩

/-- Exact core budget, derived from its actual edge union. -/
theorem matchingCore_weight (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) (x : V → ℝ) :
    (∑ p ∈ M.matchingCore P D, ∏ a ∈ p, x a) =
      ((∑ a ∈ M.leftVertices P, x a) ^ 2 +
        (∑ a ∈ M.rightVertices P, x a) ^ 2 - D.defect x x) / 2 := by
  have hXY := M.disjoint_left_right P
  have hAB : Disjoint ((M.leftVertices P).powersetCard 2)
      ((M.rightVertices P).powersetCard 2) := by
    apply (Finset.disjoint_powersetCard_powersetCard _ _ 2).mpr
    rw [Finset.disjoint_iff_inter_eq_empty.mp hXY]
    simp
  have hAR : Disjoint ((M.leftVertices P).powersetCard 2) (unorderedPairs D.pairs) := by
    apply Finset.disjoint_left.mpr
    intro p hp hR
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hR
    exact Finset.disjoint_left.mp hXY
      ((Finset.mem_powersetCard.mp hp).1 (by simp)) (D.right_mem (a, b) hab)
  have hBR : Disjoint ((M.rightVertices P).powersetCard 2) (unorderedPairs D.pairs) := by
    apply Finset.disjoint_left.mpr
    intro p hp hR
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hR
    exact Finset.disjoint_left.mp hXY (D.left_mem (a, b) hab)
      ((Finset.mem_powersetCard.mp hp).1 (by simp))
  rw [matchingCore, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩),
    Finset.sum_union hAB, unorderedPairs_weight hXY D.pairs
      (fun p hp => Finset.mem_product.mpr ⟨D.left_mem p hp, D.right_mem p hp⟩)]
  change elementary (M.leftVertices P) x 2 + elementary (M.rightVertices P) x 2 +
    D.weight x x = _
  have hX := elementary_second_identity (M.leftVertices P) x
  have hY := elementary_second_identity (M.rightVertices P) x
  have hD := D.defect_identity x x
  linarith

/-- The complete ordinary module link, as an actual finite set of unordered pairs. -/
def matchedLink (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) : Finset (Finset V) :=
  M.link P (M.matchingCore P D)

theorem matchedLink_eq (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) :
    M.matchedLink P D =
      ((M.outsidePairs P ∪ (M.leftVertices P).powersetCard 2) ∪
        (M.rightVertices P).powersetCard 2) ∪ unorderedPairs D.pairs := by
  simp only [matchedLink, link, matchingCore, Finset.union_assoc]

theorem matchedLink_uniform (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P))
    (p : Finset V) (hp : p ∈ M.matchedLink P D) : p.card = 2 :=
  M.link_uniform P (M.matchingCore P D) (M.matchingCore_subset P D) p hp

theorem matchedLink_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) :
    M.matchedLink P D ⊆ I.powersetCard 2 :=
  M.link_subset P (M.matchingCore P D) (M.matchingCore_subset P D)

/-- The V5 ordinary-module identity for the real saturated pair set. -/
theorem matchedLink_weight (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (D : PartialMatching (M.leftVertices P) (M.rightVertices P)) (x : V → ℝ) :
    (∑ p ∈ M.matchedLink P D, ∏ a ∈ p, x a) =
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) - D.defect x x / 2 :=
  M.link_weight_of_core_weight P (M.matchingCore P D) (M.matchingCore_subset P D)
    x (D.defect x x) (M.matchingCore_weight P D x)

end TuranUniversality.StructuralThree.ModuleData
