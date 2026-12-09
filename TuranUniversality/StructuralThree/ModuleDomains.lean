module

public import TuranUniversality.StructuralThree.RootScalar
public import TuranUniversality.Weighted.TypedLink

@[expose] public section

/-!
# Actual vertex domains and the baseline outside a physical module

A module side is a union of actual physical-type classes. The baseline outside
the whole module domain is retained, while the pairs inside that domain are
supplied by the module's actual relation. All weight identities allow signed
weights and empty classes.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v

variable {V : Type u} {Kinds : Type v} [DecidableEq V]
  [Fintype Kinds] {I : Finset V}

def verticesOfTypes (P : TypePartition I Kinds) (T : Finset Kinds) : Finset V :=
  T.biUnion P.block

@[simp] theorem mem_verticesOfTypes (P : TypePartition I Kinds) (T : Finset Kinds) (a : V) :
    a ∈ verticesOfTypes P T ↔ ∃ A ∈ T, a ∈ P.block A := by
  simp [verticesOfTypes]

theorem verticesOfTypes_subset (P : TypePartition I Kinds) (T : Finset Kinds) :
    verticesOfTypes P T ⊆ I := by
  intro a ha
  obtain ⟨A, _, hA⟩ := (mem_verticesOfTypes P T a).mp ha
  exact P.block_subset A hA

theorem verticesOfTypes_disjoint (P : TypePartition I Kinds) {T U : Finset Kinds}
    (hTU : Disjoint T U) : Disjoint (verticesOfTypes P T) (verticesOfTypes P U) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨A, hAT, haA⟩ := (mem_verticesOfTypes P T a).mp ha
  obtain ⟨B, hBU, haB⟩ := (mem_verticesOfTypes P U a).mp hb
  have hAB := P.block_index_unique haA haB
  exact Finset.disjoint_left.mp hTU hAT (hAB ▸ hBU)

theorem verticesOfTypes_union [DecidableEq Kinds] (P : TypePartition I Kinds)
    (T U : Finset Kinds) :
    verticesOfTypes P (T ∪ U) = verticesOfTypes P T ∪ verticesOfTypes P U := by
  exact Finset.union_biUnion

theorem sum_verticesOfTypes (P : TypePartition I Kinds) (T : Finset Kinds) (f : V → ℝ) :
    (∑ a ∈ verticesOfTypes P T, f a) = ∑ A ∈ T, ∑ a ∈ P.block A, f a := by
  exact Finset.sum_biUnion (fun A _ B _ hAB =>
    P.disjoint (Set.mem_univ A) (Set.mem_univ B) hAB)

theorem mass_verticesOfTypes (P : TypePartition I Kinds) (T : Finset Kinds) (x : V → ℝ) :
    (∑ a ∈ verticesOfTypes P T, x a) = ∑ A ∈ T, P.mass x A :=
  sum_verticesOfTypes P T x

private def withinPairsOfTypes (P : TypePartition I Kinds) (T : Finset Kinds) :
    Finset (Finset V) := T.biUnion fun A => (P.block A).powersetCard 2

private theorem withinPairsOfTypes_subset (P : TypePartition I Kinds) (T : Finset Kinds) :
    withinPairsOfTypes P T ⊆ (verticesOfTypes P T).powersetCard 2 := by
  intro p hp
  obtain ⟨A, hA, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
  apply Finset.mem_powersetCard.mpr
  exact ⟨fun a ha => (mem_verticesOfTypes P T a).mpr ⟨A, hA, hsub ha⟩, hcard⟩

private theorem withinPairsOfTypes_eq (P : TypePartition I Kinds) (T : Finset Kinds) :
    withinPairsOfTypes P T = P.withinPairs ∩ (verticesOfTypes P T).powersetCard 2 := by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨A, hA, hpA⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_inter.mpr ⟨P.within_block_subset A hpA,
      withinPairsOfTypes_subset P T hp⟩
  · intro p hp
    obtain ⟨hpW, hpT⟩ := Finset.mem_inter.mp hp
    obtain ⟨A, _, hpA⟩ := Finset.mem_biUnion.mp hpW
    obtain ⟨hsubA, hcard⟩ := Finset.mem_powersetCard.mp hpA
    obtain ⟨a, ha⟩ : p.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hBT, haB⟩ := (mem_verticesOfTypes P T a).mp
      ((Finset.mem_powersetCard.mp hpT).1 ha)
    have hAB := P.block_index_unique (hsubA ha) haB
    exact Finset.mem_biUnion.mpr ⟨A, hAB ▸ hBT, hpA⟩

variable [DecidableEq Kinds]

/-- The cross-type pairs entirely inside a union of classes have exactly the
elementary symmetric polynomial of those type masses. -/
theorem crossPairs_within_types_weight (P : TypePartition I Kinds)
    (T : Finset Kinds) (x : V → ℝ) :
    (∑ p ∈ P.crossPairs ∩ (verticesOfTypes P T).powersetCard 2, ∏ a ∈ p, x a) =
      elementary T (P.mass x) 2 := by
  have hsub : (verticesOfTypes P T).powersetCard 2 ⊆ I.powersetCard 2 := by
    intro p hp
    obtain ⟨hpT, hcard⟩ := Finset.mem_powersetCard.mp hp
    exact Finset.mem_powersetCard.mpr ⟨hpT.trans (verticesOfTypes_subset P T), hcard⟩
  have hsets : P.crossPairs ∩ (verticesOfTypes P T).powersetCard 2 =
      (verticesOfTypes P T).powersetCard 2 \ withinPairsOfTypes P T := by
    rw [withinPairsOfTypes_eq]
    ext p
    simp only [TypePartition.crossPairs, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hpW⟩, hpT⟩
      exact ⟨hpT, fun h => hpW h.1⟩
    · rintro ⟨hpT, hn⟩
      exact ⟨⟨hsub hpT, fun hpW => hn ⟨hpW, hpT⟩⟩, hpT⟩
  rw [hsets]
  have hpartition := Finset.sum_sdiff (withinPairsOfTypes_subset P T)
    (f := fun p => ∏ a ∈ p, x a)
  have hwithin : (∑ p ∈ withinPairsOfTypes P T, ∏ a ∈ p, x a) =
      ∑ A ∈ T, elementary (P.block A) x 2 := by
    exact Finset.sum_biUnion (fun A _ B _ hAB =>
      P.pair_classes_disjoint (Set.mem_univ A) (Set.mem_univ B) hAB)
  rw [hwithin] at hpartition
  have hvertices := elementary_second_identity (verticesOfTypes P T) x
  have htypes := elementary_second_identity T (P.mass x)
  rw [mass_verticesOfTypes] at hvertices
  have hblocks : 2 * (∑ A ∈ T, elementary (P.block A) x 2) =
      (∑ A ∈ T, (P.mass x A) ^ 2) - ∑ a ∈ verticesOfTypes P T, (x a) ^ 2 := by
    rw [Finset.mul_sum, sum_verticesOfTypes, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun A _ => elementary_second_identity (P.block A) x
  change _ + _ = elementary (verticesOfTypes P T) x 2 at hpartition
  linarith

namespace ModuleData

def leftVertices (M : ModuleData Kinds) (P : TypePartition I Kinds) : Finset V :=
  verticesOfTypes P M.leftTypes

def rightVertices (M : ModuleData Kinds) (P : TypePartition I Kinds) : Finset V :=
  verticesOfTypes P M.rightTypes

def domain (M : ModuleData Kinds) (P : TypePartition I Kinds) : Finset V :=
  M.leftVertices P ∪ M.rightVertices P

theorem domain_eq (M : ModuleData Kinds) (P : TypePartition I Kinds) :
    M.domain P = verticesOfTypes P (M.leftTypes ∪ M.rightTypes) :=
  (verticesOfTypes_union P M.leftTypes M.rightTypes).symm

theorem disjoint_left_right (M : ModuleData Kinds) (P : TypePartition I Kinds) :
    Disjoint (M.leftVertices P) (M.rightVertices P) :=
  verticesOfTypes_disjoint P M.disjoint

theorem domain_subset (M : ModuleData Kinds) (P : TypePartition I Kinds) :
    M.domain P ⊆ I := by
  rw [M.domain_eq]
  exact verticesOfTypes_subset P _

theorem left_mass (M : ModuleData Kinds) (P : TypePartition I Kinds) (x : V → ℝ) :
    (∑ a ∈ M.leftVertices P, x a) = ∑ A ∈ M.leftTypes, P.mass x A :=
  mass_verticesOfTypes P M.leftTypes x

theorem right_mass (M : ModuleData Kinds) (P : TypePartition I Kinds) (x : V → ℝ) :
    (∑ a ∈ M.rightVertices P, x a) = ∑ A ∈ M.rightTypes, P.mass x A :=
  mass_verticesOfTypes P M.rightTypes x

/-- The different-type baseline for pairs not contained in the module domain. -/
def outsidePairs (M : ModuleData Kinds) (P : TypePartition I Kinds) : Finset (Finset V) :=
  P.crossPairs \ (M.domain P).powersetCard 2

theorem outsidePairs_uniform (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (p : Finset V) (hp : p ∈ M.outsidePairs P) : p.card = 2 := by
  exact (Finset.mem_powersetCard.mp
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2

theorem outsidePairs_subset (M : ModuleData Kinds) (P : TypePartition I Kinds) :
    M.outsidePairs P ⊆ I.powersetCard 2 := by
  intro p hp
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1

theorem outsidePairs_disjoint_domain (M : ModuleData Kinds) (P : TypePartition I Kinds) :
    Disjoint (M.outsidePairs P) ((M.domain P).powersetCard 2) := by
  exact Finset.disjoint_left.mpr fun _ hp hD => (Finset.mem_sdiff.mp hp).2 hD

/-- Exact baseline budget shared by ordinary matching and time-star modules. -/
theorem outside_weight_identity (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (x : V → ℝ) :
    (∑ p ∈ M.outsidePairs P, ∏ a ∈ p, x a) +
        ((∑ a ∈ M.leftVertices P, x a) ^ 2 + (∑ a ∈ M.rightVertices P, x a) ^ 2) / 2 =
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) := by
  have hpartition := Finset.sum_inter_add_sum_sdiff P.crossPairs
    ((M.domain P).powersetCard 2) (fun p => ∏ a ∈ p, x a)
  have hinside := crossPairs_within_types_weight P (M.leftTypes ∪ M.rightTypes) x
  rw [← M.domain_eq] at hinside
  rw [hinside] at hpartition
  change elementary (M.leftTypes ∪ M.rightTypes) (P.mass x) 2 +
    (∑ p ∈ M.outsidePairs P, ∏ a ∈ p, x a) = P.crossWeight x at hpartition
  rw [P.crossWeight_eq] at hpartition
  have htypes := elementary_second_identity (M.leftTypes ∪ M.rightTypes) (P.mass x)
  rw [Finset.sum_union M.disjoint] at htypes
  rw [M.left_mass, M.right_mass]
  unfold correction
  nlinarith

/-- Insert an actual module pair set into the retained outside baseline. -/
def link (M : ModuleData Kinds) (P : TypePartition I Kinds) (L : Finset (Finset V)) :
    Finset (Finset V) := M.outsidePairs P ∪ L

theorem link_uniform (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (L : Finset (Finset V)) (hL : L ⊆ (M.domain P).powersetCard 2)
    (p : Finset V) (hp : p ∈ M.link P L) : p.card = 2 := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact M.outsidePairs_uniform P p hp
  · exact (Finset.mem_powersetCard.mp (hL hp)).2

theorem link_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (L : Finset (Finset V)) (hL : L ⊆ (M.domain P).powersetCard 2) :
    M.link P L ⊆ I.powersetCard 2 := by
  apply Finset.union_subset (M.outsidePairs_subset P)
  intro p hp
  obtain ⟨hpD, hcard⟩ := Finset.mem_powersetCard.mp (hL hp)
  exact Finset.mem_powersetCard.mpr ⟨hpD.trans (M.domain_subset P), hcard⟩

theorem link_weight (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (L : Finset (Finset V)) (hL : L ⊆ (M.domain P).powersetCard 2) (x : V → ℝ) :
    (∑ p ∈ M.link P L, ∏ a ∈ p, x a) =
      (∑ p ∈ M.outsidePairs P, ∏ a ∈ p, x a) + ∑ p ∈ L, ∏ a ∈ p, x a :=
  Finset.sum_union ((M.outsidePairs_disjoint_domain P).mono_right hL)

/-- A proved core identity transfers to the actual complete module link. -/
theorem link_weight_of_core_weight (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (L : Finset (Finset V)) (hL : L ⊆ (M.domain P).powersetCard 2)
    (x : V → ℝ) (energy : ℝ)
    (hcore : (∑ p ∈ L, ∏ a ∈ p, x a) =
      ((∑ a ∈ M.leftVertices P, x a) ^ 2 +
        (∑ a ∈ M.rightVertices P, x a) ^ 2 - energy) / 2) :
    (∑ p ∈ M.link P L, ∏ a ∈ p, x a) =
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) - energy / 2 := by
  rw [M.link_weight P L hL x, hcore]
  have h := M.outside_weight_identity P x
  linarith

end ModuleData

end TuranUniversality.StructuralThree
