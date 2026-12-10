module

public import TuranUniversality.StructuralThree.ActualModuleExtras
public import TuranUniversality.StructuralThree.PhysicalLinkPatch

/-! # Full symmetric-difference bounds for actual physical link cores -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualPhysicalLinkEdit

open scoped BigOperators symmDiff
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralModuleCores StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect StructuralLocalCompiler ActualModuleExtras

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w

section PairBounds

variable {Data : Type w} [Fintype Data] [DecidableEq Data] {X Y : Finset Data}

omit [Fintype Data] in
theorem matching_missing_zero (D : PartialMatching X Y) (x : Data → ℝ) :
    (∑ e ∈ (X.powersetCard 2 ∪ Y.powersetCard 2) \ MatchingCoreLinks.core D,
      ∏ a ∈ e,x a) = 0 := by
  have he : (X.powersetCard 2 ∪ Y.powersetCard 2) \ MatchingCoreLinks.core D = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
  rw [he,Finset.sum_empty]

theorem time_missing_le {Components : Type v} [Fintype Components]
    (T : StarForest X Y Components) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a) (hY : ∀ a ∈ Y,x a ≤ ω)
    (hleaf : ∀ k, (T.leaves.block k).card ≤ 2) :
    (∑ e ∈ (X.powersetCard 2 ∪ Y.powersetCard 2) \ T.pairs,
      ∏ a ∈ e,x a) ≤ ω*∑ a,x a := by
  have hs : (X.powersetCard 2 ∪ Y.powersetCard 2) \ T.pairs ⊆ T.leaves.withinPairs := by
    intro e he
    simp only [StarForest.pairs,TypePartition.crossPairs,Finset.mem_sdiff,Finset.mem_union] at he
    tauto
  calc
    _ ≤ ∑ e ∈ T.leaves.withinPairs,∏ a ∈ e,x a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Finset.prod_nonneg fun a _ => hx a)
    _ ≤ ω*∑ a ∈ Y,x a := ModuleReservoirEdit.within_leaf_weight_le T x ω hω hx hY hleaf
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
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))

local notation "C" => core terminal initial seed P E block H hH Finset.univ hcover
local notation "X" => left terminal initial seed E H Finset.univ
local notation "Y" => right terminal initial seed E H Finset.univ
local notation "JC" => jcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "RC" => rcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH Finset.univ hcover
local notation "TS" => timeSystem terminal initial seed P E block H hH Finset.univ hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH Finset.univ hcover

theorem core_missing_le (e : Module) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ a ∈ X e ∪ Y e,x a ≤ ω) :
    (∑ q ∈ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2) \ C e,
      ∏ a ∈ q,x a) ≤ ω*∑ a,x a := by
  have hn : 0 ≤ ω*∑ a,x a := mul_nonneg hω (Finset.sum_nonneg fun a _ => hx a)
  fin_cases e
  · exact (matching_missing_zero JC x).le.trans hn
  · exact (matching_missing_zero RC x).le.trans hn
  · exact (matching_missing_zero KC x).le.trans hn
  · change (∑ q ∈ ((TS).X.powersetCard 2 ∪ (Y 3).powersetCard 2) \ (TS).toStarForest.pairs,
      ∏ a ∈ q,x a) ≤ _
    rw [time_right terminal initial seed P E block H hH Finset.univ hcover]
    apply time_missing_le (TS).toStarForest x ω hω hx
    · intro a ha
      apply hdom a
      apply Finset.mem_union_right
      change a ∈ Y 3
      rwa [time_right terminal initial seed P E block H hH Finset.univ hcover]
    · exact (TS).leaf_card_le_two
  · exact (matching_missing_zero (PS).J x).le.trans hn
  · exact (matching_missing_zero (PS).F x).le.trans hn
  · exact (matching_missing_zero (PS).G x).le.trans hn

theorem core_edit_le (e : Module) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ a ∈ X e ∪ Y e,x a ≤ ω) :
    (∑ q ∈ C e ∆ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2),
      ∏ a ∈ q,x a) ≤ 2*ω*∑ a,x a := by
  rw [Finset.symmDiff_def]
  have hu := ModuleReservoirEdit.sum_union_le
    (C e \ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2))
    (((X e).powersetCard 2 ∪ (Y e).powersetCard 2) \ C e) x hx
  have he := core_extras_le terminal initial seed P E block H hH hcover e x ω hω hx hdom
  have hm := core_missing_le terminal initial seed P E block H hH hcover e x ω hω hx hdom
  linarith

variable (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})

def baselineLink (r : Roots) : Finset (Finset Data) :=
  match block r with
  | none => (typePartition kind).crossPairs
  | some e => ModuleReservoirEdit.baseline (modules terminal initial seed e) (typePartition kind)

include hdecl in
theorem completedLink_edit_le (r : Roots) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ e a, a ∈ (modules terminal initial seed e).domain (typePartition kind) → x a ≤ ω) :
    (∑ q ∈ ActualModuleLinkBounds.completedLink terminal initial seed P E block H hH hcover kind r ∆
      baselineLink terminal initial seed block kind r, ∏ a ∈ q,x a) ≤ 2*ω*∑ a,x a := by
  cases hb : block r with
  | none =>
    simp only [ActualModuleLinkBounds.completedLink, baselineLink, hb, Finset.symmDiff_def,
      Finset.sdiff_self, Finset.union_empty, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) hω) (Finset.sum_nonneg fun a _ => hx a)
  | some e =>
    have hside : (modules terminal initial seed e).leftVertices (typePartition kind) = X e ∧
        (modules terminal initial seed e).rightVertices (typePartition kind) = Y e := by
      constructor <;> symm <;>
        exact ActualModuleLinkBounds.vertices_eq terminal E H kind hdecl _
    have hs : ActualModuleLinkBounds.completedLink terminal initial seed P E block H hH hcover kind r ∆
        baselineLink terminal initial seed block kind r ⊆
        C e ∆ ((X e).powersetCard 2 ∪ (Y e).powersetCard 2) := by
      intro q hq
      simp only [ActualModuleLinkBounds.completedLink, baselineLink, hb, ModuleData.link,
        ModuleReservoirEdit.baseline, hside.1, hside.2, Finset.mem_symmDiff, Finset.mem_union] at hq ⊢
      tauto
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.prod_nonneg fun a _ => hx a)).trans
      (core_edit_le terminal initial seed P E block H hH hcover e x ω hω hx
        (fun a ha => hdom e a (by
          rw [← ActualModuleLinkBounds.domain_eq terminal initial seed E H kind hdecl]
          exact ha)))

end TuranUniversality.StructuralThree.ActualPhysicalLinkEdit
