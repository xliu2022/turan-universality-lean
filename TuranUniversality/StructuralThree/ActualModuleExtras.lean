module

public import TuranUniversality.StructuralThree.ActualModuleLinkBounds
public import TuranUniversality.StructuralThree.ModuleReservoirEdit

@[expose] public section

/-! # Actual module edges outside the reservoir baseline

Every observed link is contained in its extracted matching or time-star
completion. The extra edges of that completion are actual matching pairs
or recorded center--leaf pairs, so their weight is controlled by small
physical atoms without assuming saturation of the source graph.
-/

namespace TuranUniversality.StructuralThree.ActualModuleExtras

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralModuleCores StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect StructuralLocalCompiler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w

section PairBounds

variable {Data : Type w} [Fintype Data] [DecidableEq Data] {X Y : Finset Data}

theorem matching_extras_le (D : PartialMatching X Y) (hXY : Disjoint X Y)
    (x : Data → ℝ) (ω : ℝ) (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hY : ∀ a ∈ Y,x a ≤ ω) :
    (∑ e ∈ MatchingCoreLinks.core D \ (X.powersetCard 2 ∪ Y.powersetCard 2),
      ∏ a ∈ e,x a) ≤ ω*∑ a,x a := by
  have hs : MatchingCoreLinks.core D \ (X.powersetCard 2 ∪ Y.powersetCard 2) ⊆
      unorderedPairs D.pairs := by
    intro e he
    simp only [MatchingCoreLinks.core,Finset.mem_sdiff,Finset.mem_union] at he
    tauto
  calc
    _ ≤ ∑ e ∈ unorderedPairs D.pairs,∏ a ∈ e,x a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Finset.prod_nonneg fun a _ => hx a)
    _ = D.weight x x := unorderedPairs_weight hXY _
      (fun q hq => Finset.mem_product.mpr ⟨D.left_mem q hq,D.right_mem q hq⟩) x
    _ ≤ ω*∑ a ∈ X,x a := ModuleReservoirEdit.matching_weight_le D x ω hω hx hY
    _ ≤ ω*∑ a,x a := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hx a)) hω

theorem time_extras_le {Components : Type v} [Fintype Components]
    (T : StarForest X Y Components) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a) (hX : ∀ a ∈ X,x a ≤ ω) :
    (∑ e ∈ T.pairs \ (X.powersetCard 2 ∪ Y.powersetCard 2),
      ∏ a ∈ e,x a) ≤ ω*∑ a,x a := by
  have hs : T.pairs \ (X.powersetCard 2 ∪ Y.powersetCard 2) ⊆ T.recordedPairs := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · exact (hn (Finset.mem_union_left _ he)).elim
      · exact (hn (Finset.mem_union_right _ (Finset.mem_sdiff.mp he).1)).elim
    · exact he
  calc
    _ ≤ ∑ e ∈ T.recordedPairs,∏ a ∈ e,x a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Finset.prod_nonneg fun a _ => hx a)
    _ ≤ ω*∑ a ∈ Y,x a := ModuleReservoirEdit.recorded_weight_le T x ω hω hx hX
    _ ≤ ω*∑ a,x a := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hx a)) hω

end PairBounds

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))

local notation "C" => core terminal initial seed P E block H hH Finset.univ hcover
local notation "X" => left terminal initial seed E H Finset.univ
local notation "Y" => right terminal initial seed E H Finset.univ
local notation "JC" => jcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "RC" => rcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "TS" => timeSystem terminal initial seed P E block H hH Finset.univ hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH Finset.univ hcover

theorem core_extras_le (e : Module) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ a ∈ X e ∪ Y e,x a ≤ ω) :
    (∑ q ∈ C e \ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2),
      ∏ a ∈ q,x a) ≤ ω*∑ a,x a := by
  fin_cases e
  · exact matching_extras_le JC (sides_disjoint terminal initial seed E H Finset.univ 0)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))
  · exact matching_extras_le RC (sides_disjoint terminal initial seed E H Finset.univ 1)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))
  · exact matching_extras_le KC (sides_disjoint terminal initial seed E H Finset.univ 2)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))
  · change (∑ q ∈ (TS).toStarForest.pairs \ ((TS).X.powersetCard 2 ∪ (Y 3).powersetCard 2),
      ∏ a ∈ q,x a) ≤ _
    rw [time_right terminal initial seed P E block H hH Finset.univ hcover]
    exact time_extras_le (TS).toStarForest x ω hω hx
      (fun a ha => hdom a (Finset.mem_union_left _ ha))
  · exact matching_extras_le (PS).J (sides_disjoint terminal initial seed E H Finset.univ 4)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))
  · exact matching_extras_le (PS).F (sides_disjoint terminal initial seed E H Finset.univ 5)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))
  · exact matching_extras_le (PS).G (sides_disjoint terminal initial seed E H Finset.univ 6)
      x ω hω hx (fun a ha => hdom a (Finset.mem_union_right _ ha))

variable (kind : Data → Kind State terminal)
  (hdecl : ∀ a,GuardedRootCode.candidates E (outer H) a = {kind a})

include hdecl hH hcover in
theorem dataLink_extras_le (r : Roots) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ e a,a ∈ (modules terminal initial seed e).domain (typePartition kind) → x a ≤ ω) :
    (∑ q ∈ (RootedModel.ofRGraph H).dataLink r \
      (match block r with
      | none => (typePartition kind).crossPairs
      | some e => ModuleReservoirEdit.baseline (modules terminal initial seed e) (typePartition kind)),
      ∏ a ∈ q,x a) ≤ ω*∑ a,x a := by
  have hs := ActualModuleLinkBounds.dataLink_subset terminal initial seed P E block H hH hcover kind hdecl r
  cases hb : block r with
  | none =>
    change (RootedModel.ofRGraph H).dataLink r ⊆ _ at hs
    have he : (RootedModel.ofRGraph H).dataLink r \ (typePartition kind).crossPairs = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (by simpa [ActualModuleLinkBounds.completedLink,hb] using hs)
    rw [he,Finset.sum_empty]
    exact mul_nonneg hω (Finset.sum_nonneg fun a _ => hx a)
  | some e =>
    have hs' : (RootedModel.ofRGraph H).dataLink r \
        ModuleReservoirEdit.baseline (modules terminal initial seed e) (typePartition kind) ⊆
        C e \ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2) := by
      intro q hq
      obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hq
      have hc := hs hq
      simp only [ActualModuleLinkBounds.completedLink,hb,ModuleData.link] at hc
      apply Finset.mem_sdiff.mpr
      constructor
      · rcases Finset.mem_union.mp hc with hout | hcore
        · exact (hn (Finset.mem_union_left _ hout)).elim
        · exact hcore
      · intro hside
        apply hn
        apply Finset.mem_union_right
        simpa only [left,right,ActualModuleLinkBounds.vertices_eq terminal E H kind hdecl,
          ModuleData.leftVertices,ModuleData.rightVertices] using hside
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs'
      (fun _ _ _ => Finset.prod_nonneg fun a _ => hx a)).trans
      (core_extras_le terminal initial seed P E block H hH hcover e x ω hω hx
        (fun a ha => hdom e a (by
          rw [← ActualModuleLinkBounds.domain_eq terminal initial seed E H kind hdecl]
          exact ha)))

end TuranUniversality.StructuralThree.ActualModuleExtras
