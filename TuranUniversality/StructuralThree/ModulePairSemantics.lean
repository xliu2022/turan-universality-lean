module

public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics

@[expose] public section

/-! # Pointwise semantics of completed physical links -/

namespace TuranUniversality.StructuralThree

open Weighted

universe u v w
variable {Data : Type u} [DecidableEq Data]

theorem pair_mem_powersetCard_iff {a b : Data} (h : a ≠ b) (X : Finset Data) :
    {a,b} ∈ X.powersetCard 2 ↔ a ∈ X ∧ b ∈ X := by
  simp [Finset.mem_powersetCard,Finset.card_pair h,Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

theorem pair_mem_unorderedPairs_iff (Q : Finset (Data × Data)) (a b : Data) :
    {a,b} ∈ unorderedPairs Q ↔ (a,b) ∈ Q ∨ (b,a) ∈ Q := by
  constructor
  · rintro hh
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hh
    have hs : ({x,y} : Set Data) = {a,b} := by
      simpa only [Finset.coe_insert,Finset.coe_singleton] using
        congrArg (fun s : Finset Data => (s : Set Data)) he
    rcases Set.pair_eq_pair_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (h | h)
    · exact Finset.mem_image.mpr ⟨(a,b),h,rfl⟩
    · exact Finset.mem_image.mpr ⟨(b,a),h,by simp [Finset.pair_comm]⟩

namespace WeightedPairSemantics

variable {Kinds : Type v} [Fintype Kinds] {I : Finset Data}

theorem cross_pair_iff (P : TypePartition I Kinds) {a b : Data} (hab : a ≠ b) :
    {a,b} ∈ P.crossPairs ↔ a ∈ I ∧ b ∈ I ∧
      ¬ ∃ k, a ∈ P.block k ∧ b ∈ P.block k := by
  simp only [TypePartition.crossPairs,TypePartition.withinPairs,Finset.mem_sdiff,
    Finset.mem_biUnion,Finset.mem_univ,true_and,pair_mem_powersetCard_iff hab]
  tauto

end WeightedPairSemantics

namespace ModuleRelation

variable {Kinds : Type v} {Components : Type w}
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {I : Finset Data} {M : ModuleData Kinds} {P : TypePartition I Kinds}

theorem link_pair_iff (R : ModuleRelation M P Components) {a b : Data} (hab : a ≠ b) :
    {a,b} ∈ R.link ↔
      {a,b} ∈ M.outsidePairs P ∨
      (a ∈ M.leftVertices P ∧ b ∈ M.leftVertices P) ∨
      (a ∈ M.rightVertices P ∧ b ∈ M.rightVertices P ∧ ¬ R.coLeaves a b) ∨
      (a,b) ∈ R.incidence ∨ (b,a) ∈ R.incidence := by
  cases R with
  | matching D =>
    simp only [link,ModuleData.matchedLink,ModuleData.link,ModuleData.matchingCore,
      Finset.mem_union,pair_mem_powersetCard_iff hab,pair_mem_unorderedPairs_iff,
      coLeaves,not_false_eq_true,and_true,incidence]
    tauto
  | time T =>
    simp only [link,ModuleData.timeLink,ModuleData.link,StarForest.pairs,
      StarForest.recordedPairs,Finset.mem_union,pair_mem_powersetCard_iff hab,
      WeightedPairSemantics.cross_pair_iff T.leaves hab,pair_mem_unorderedPairs_iff,
      coLeaves,incidence]
    tauto

end ModuleRelation

end TuranUniversality.StructuralThree
