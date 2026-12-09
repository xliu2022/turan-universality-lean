module

public import TuranUniversality.Weighted.TypedLink

/-! # Actual finite time-star links

A component has at most one center and an arbitrary finite set of leaves.
Centers and leaves partition the two disjoint domains.  A component without a
center has at most one leaf, so such components are genuine isolated leaves.
Empty components and isolated centers are allowed.  The bound of two leaves
used in the computational grammar is not needed for the weighted identity.

The allowed pairs are the actual distinct pairs within the center domain, the
leaf pairs from different components, and the recorded center--leaf pairs.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v

variable {Data : Type u} [DecidableEq Data]
  {Components : Type v} [Fintype Components]

structure StarForest (X Y : Finset Data) (Components : Type v) [Fintype Components] where
  disjoint : Disjoint X Y
  centers : TypePartition X Components
  leaves : TypePartition Y Components
  center_card : ∀ k, (centers.block k).card ≤ 1
  centerless_leaf_card : ∀ k, centers.block k = ∅ → (leaves.block k).card ≤ 1

namespace StarForest

variable {X Y : Finset Data}

/-- Oriented incidences, with the center first. -/
def recorded (S : StarForest X Y Components) : Finset (Data × Data) :=
  Finset.univ.biUnion fun k => S.centers.block k ×ˢ S.leaves.block k

def recordedPairs (S : StarForest X Y Components) : Finset (Finset Data) :=
  unorderedPairs S.recorded

/-- The actual pair set in the link of a time-module root. -/
def pairs (S : StarForest X Y Components) : Finset (Finset Data) :=
  (X.powersetCard 2 ∪ S.leaves.crossPairs) ∪ S.recordedPairs

noncomputable def defect (S : StarForest X Y Components) (x : Data → ℝ) : ℝ :=
  ∑ k, (S.centers.mass x k - S.leaves.mass x k) ^ 2

theorem defect_nonneg (S : StarForest X Y Components) (x : Data → ℝ) :
    0 ≤ S.defect x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem recorded_subset_product (S : StarForest X Y Components) :
    S.recorded ⊆ X ×ˢ Y := by
  intro p hp
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_product.mpr
    ⟨S.centers.block_subset k (Finset.mem_product.mp hk).1,
      S.leaves.block_subset k (Finset.mem_product.mp hk).2⟩

theorem recordedPairs_subset_completePairs (S : StarForest X Y Components) :
    S.recordedPairs ⊆ completePairs X Y :=
  Finset.image_mono _ S.recorded_subset_product

theorem recordedPairs_uniform (S : StarForest X Y Components)
    (p : Finset Data) (hp : p ∈ S.recordedPairs) : p.card = 2 := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  have hxy := Finset.mem_product.mp (S.recorded_subset_product hab)
  simp [pair_endpoints_ne S.disjoint hxy.1 hxy.2]

theorem recordedPairs_subset (S : StarForest X Y Components) :
    S.recordedPairs ⊆ (X ∪ Y).powersetCard 2 := by
  intro p hp
  refine Finset.mem_powersetCard.mpr ⟨?_, S.recordedPairs_uniform p hp⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  have hxy := Finset.mem_product.mp (S.recorded_subset_product hab)
  exact Finset.insert_subset (Finset.mem_union_left _ hxy.1)
    (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hxy.2))

theorem pairs_subset (S : StarForest X Y Components) :
    S.pairs ⊆ (X ∪ Y).powersetCard 2 := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_powersetCard.mpr
        ⟨hsub.trans Finset.subset_union_left, hcard⟩
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1
      exact Finset.mem_powersetCard.mpr
        ⟨hsub.trans Finset.subset_union_right, hcard⟩
  · exact S.recordedPairs_subset hp

theorem pairs_uniform (S : StarForest X Y Components)
    (p : Finset Data) (hp : p ∈ S.pairs) : p.card = 2 :=
  (Finset.mem_powersetCard.mp (S.pairs_subset hp)).2

theorem center_leaf_disjoint (S : StarForest X Y Components) :
    Disjoint (X.powersetCard 2) S.leaves.crossPairs := by
  apply Finset.disjoint_left.mpr
  intro p hpX hpY
  obtain ⟨hsubX, hcard⟩ := Finset.mem_powersetCard.mp hpX
  have hsubY := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hpY).1).1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
  exact Finset.disjoint_left.mp S.disjoint (hsubX ha) (hsubY ha)

theorem center_recorded_disjoint (S : StarForest X Y Components) :
    Disjoint (X.powersetCard 2) S.recordedPairs := by
  apply Finset.disjoint_left.mpr
  intro p hpX hp
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  have hbY := (Finset.mem_product.mp (S.recorded_subset_product hab)).2
  have hbX := (Finset.mem_powersetCard.mp hpX).1 (by simp : b ∈ ({a, b} : Finset Data))
  exact Finset.disjoint_left.mp S.disjoint hbX hbY

theorem leaf_recorded_disjoint (S : StarForest X Y Components) :
    Disjoint S.leaves.crossPairs S.recordedPairs := by
  apply Finset.disjoint_left.mpr
  intro p hpY hp
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hp
  have haX := (Finset.mem_product.mp (S.recorded_subset_product hab)).1
  have haY := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hpY).1).1
    (by simp : a ∈ ({a, b} : Finset Data))
  exact Finset.disjoint_left.mp S.disjoint haX haY

theorem recordedPairs_weight (S : StarForest X Y Components) (x : Data → ℝ) :
    (∑ p ∈ S.recordedPairs, ∏ a ∈ p, x a) =
      ∑ k, S.centers.mass x k * S.leaves.mass x k := by
  classical
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set Components)
      (fun k => S.centers.block k ×ˢ S.leaves.block k) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact Finset.disjoint_left.mp (S.centers.disjoint hi hj hij)
      (Finset.mem_product.mp hpi).1 (Finset.mem_product.mp hpj).1
  rw [recordedPairs, unorderedPairs_weight S.disjoint _ S.recorded_subset_product,
    recorded, Finset.sum_biUnion (by simpa using hdisj)]
  apply Finset.sum_congr rfl
  intro k hk
  unfold TypePartition.mass
  rw [Finset.sum_product, Finset.sum_mul_sum]

theorem center_second_moment (S : StarForest X Y Components) (x : Data → ℝ) :
    (∑ k, (S.centers.mass x k) ^ 2) = ∑ a ∈ X, (x a) ^ 2 := by
  calc
    (∑ k, (S.centers.mass x k) ^ 2) =
        ∑ k, ∑ a ∈ S.centers.block k, (x a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hempty : S.centers.block k = ∅
      · simp [TypePartition.mass, hempty]
      · have hcard : (S.centers.block k).card = 1 := by
          have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
          have hle := S.center_card k
          omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        simp [TypePartition.mass, ha]
    _ = _ := S.centers.sum_blocks (fun a => (x a) ^ 2)

theorem leaf_cross_weight (S : StarForest X Y Components) (x : Data → ℝ) :
    2 * (∑ p ∈ S.leaves.crossPairs, ∏ a ∈ p, x a) =
      (∑ a ∈ Y, x a) ^ 2 - ∑ k, (S.leaves.mass x k) ^ 2 := by
  classical
  change 2 * S.leaves.crossWeight x = _
  rw [S.leaves.crossWeight_eq]
  have hmass : (∑ k, S.leaves.mass x k) = ∑ a ∈ Y, x a := S.leaves.sum_blocks x
  simpa only [hmass] using elementary_second_identity Finset.univ (S.leaves.mass x)

theorem defect_identity (S : StarForest X Y Components) (x : Data → ℝ) :
    S.defect x = (∑ a ∈ X, (x a) ^ 2) + (∑ k, (S.leaves.mass x k) ^ 2) -
      2 * ∑ k, S.centers.mass x k * S.leaves.mass x k := by
  have hsq : ∀ k, (S.centers.mass x k - S.leaves.mass x k) ^ 2 =
      (S.centers.mass x k) ^ 2 + (S.leaves.mass x k) ^ 2 -
        2 * (S.centers.mass x k * S.leaves.mass x k) := by
    intro k
    ring
  unfold defect
  simp_rw [hsq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    S.center_second_moment]

/-- Exact weighted sum of the actual allowed pairs.  Weights may be signed. -/
theorem pairs_weight (S : StarForest X Y Components) (x : Data → ℝ) :
    (∑ p ∈ S.pairs, ∏ a ∈ p, x a) =
      ((∑ a ∈ X, x a) ^ 2 + (∑ a ∈ Y, x a) ^ 2 - S.defect x) / 2 := by
  have hdisj : Disjoint (X.powersetCard 2 ∪ S.leaves.crossPairs) S.recordedPairs :=
    Finset.disjoint_union_left.mpr ⟨S.center_recorded_disjoint, S.leaf_recorded_disjoint⟩
  rw [pairs, Finset.sum_union hdisj, Finset.sum_union S.center_leaf_disjoint,
    S.recordedPairs_weight]
  have hx := elementary_second_identity X x
  change 2 * (∑ p ∈ X.powersetCard 2, ∏ a ∈ p, x a) =
    (∑ a ∈ X, x a) ^ 2 - ∑ a ∈ X, (x a) ^ 2 at hx
  have hy := S.leaf_cross_weight x
  have hd := S.defect_identity x
  linarith

end StarForest

end TuranUniversality.StructuralThree
