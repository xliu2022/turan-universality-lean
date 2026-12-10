module

public import TuranUniversality.StructuralThree.StructuralModuleCores
public import TuranUniversality.StructuralThree.TypedData
public import TuranUniversality.StructuralThree.ModuleDomains
public import TuranUniversality.StructuralThree.ActualRootedLinks

@[expose] public section

/-! # One-root bounds with the seven defects of the actual graph

On a fully declared finite carrier, the completed module cores contain every
observed one-root incidence. Their exact weighted identities give an upper
bound on each original link, subtracting its actual physical defect. No
claim that all completed links can be added simultaneously is used.
-/

namespace TuranUniversality.StructuralThree.ActualModuleLinkBounds

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction
  DecodedGuardedPatterns RootedGraphSplit StructuralLocalCompiler
  StructuralPhysicalDefect

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})

local notation "Q" => typePartition kind
local notation "C" => StructuralModuleCores.core terminal initial seed P E block H hH
  Finset.univ hcover
local notation "D" => moduleDefect terminal initial seed P E block H hH Finset.univ hcover

omit [Fintype Roots] in
include hdecl in
theorem vertices_eq (T : Finset (Kind State terminal)) :
    vertices E (outer H) T Finset.univ = verticesOfTypes Q T := by
  ext a
  simp only [mem_vertices, Finset.mem_univ, true_and,
    DecodedMatchingCatalogue.DeclaredIn, hdecl, Finset.singleton_inj,
    mem_verticesOfTypes, mem_typePartition]

omit [Fintype Roots] in
include hdecl in
theorem domain_eq (e : Module) :
    StructuralModuleCores.left terminal initial seed E H Finset.univ e ∪
      StructuralModuleCores.right terminal initial seed E H Finset.univ e =
        (modules terminal initial seed e).domain Q := by
  unfold StructuralModuleCores.left StructuralModuleCores.right ModuleData.domain
    ModuleData.leftVertices ModuleData.rightVertices
  rw [vertices_eq terminal E H kind hdecl, vertices_eq terminal E H kind hdecl]

noncomputable def completedLink (r : Roots) : Finset (Finset Data) :=
  match block r with
  | none => (Q).crossPairs
  | some e => (modules terminal initial seed e).link Q (C e)

omit [Fintype Roots] in
theorem cross_pair {a c : Data} (h : kind a ≠ kind c) : {a,c} ∈ (Q).crossPairs := by
  apply (Q).completePairs_subset_cross (kind a) (kind c) h
  exact Finset.mem_image.mpr ⟨(a,c), Finset.mem_product.mpr
    ⟨(mem_typePartition kind _ _).mpr rfl, (mem_typePartition kind _ _).mpr rfl⟩, rfl⟩

omit [Fintype Roots] in
theorem mem_domain (e : Module) (a : Data) :
    a ∈ (modules terminal initial seed e).domain Q ↔
      kind a ∈ StructuralLocalGrammar.domain terminal initial seed e := by
  rw [ModuleData.domain_eq]
  simp only [mem_verticesOfTypes, mem_typePartition]
  unfold StructuralLocalGrammar.domain
  aesop

include hdecl in
theorem dataLink_subset (r : Roots) :
    (RootedModel.ofRGraph H).dataLink r ⊆
      completedLink terminal initial seed P E block H hH hcover kind r := by
  intro p hp
  obtain ⟨a,c,hac,rfl⟩ := Finset.card_eq_two.mp
    ((RootedModel.ofRGraph H).dataLink_uniform r p hp)
  have hr : Relation block (outer H) (block r) a c := by
    refine ⟨r,rfl, (mem_outer H _).mpr ⟨?_,r,by simp⟩⟩
    exact (ActualRootedLinks.dataPair_mem H r a c).mp hp
  have ha := StructuralLocalGrammar.allowed_of_free terminal initial seed E block
    (outer H) (inner H) (rules_of_free terminal initial seed P E block H hH)
    (block r) (kind a) (kind c) a c (hdecl a) (hdecl c) hr
  unfold completedLink
  cases hb : block r with
  | none =>
    rw [hb] at ha
    exact cross_pair terminal kind ((StructuralLocalGrammar.allowed_unindexed
      terminal initial seed _ _).mp ha)
  | some e =>
    by_cases hd : {a,c} ∈ ((modules terminal initial seed e).domain Q).powersetCard 2
    · apply Finset.mem_union_right
      have hsub := (Finset.mem_powersetCard.mp hd).1
      apply StructuralModuleCores.actual_pair_mem_core terminal initial seed P E block H hH
        Finset.univ hcover e
      · rw [domain_eq terminal initial seed E H kind hdecl]
        exact hsub (by simp)
      · rw [domain_eq terminal initial seed E H kind hdecl]
        exact hsub (by simp)
      · simpa only [hb] using hr
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨cross_pair terminal kind ?_,hd⟩
      rw [hb] at ha
      rcases ha with hne | hboth
      · exact hne
      · exfalso
        apply hd
        apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.insert_subset_iff.mpr ⟨(mem_domain terminal initial seed kind e a).mpr hboth.1,
          Finset.singleton_subset_iff.mpr ((mem_domain terminal initial seed kind e c).mpr hboth.2)⟩,
          Finset.card_pair hac⟩

include hdecl in
theorem completedLink_weight (r : Roots) (x : Data → ℝ) :
    (∑ p ∈ completedLink terminal initial seed P E block H hH hcover kind r,
      ∏ a ∈ p, x a) = elementary Finset.univ ((Q).mass x) 2 +
        (match block r with
        | none => 0
        | some e => (modules terminal initial seed e).correction ((Q).mass x) - D x e / 2) := by
  unfold completedLink
  cases hb : block r with
  | none => simpa only [TypePartition.crossWeight, add_zero] using (Q).crossWeight_eq x
  | some e =>
    dsimp only
    rw [← add_sub_assoc]
    apply ModuleData.link_weight_of_core_weight
    · rw [← domain_eq terminal initial seed E H kind hdecl]
      exact StructuralModuleCores.core_subset terminal initial seed P E block H hH
        Finset.univ hcover e
    · have h := StructuralModuleCores.core_weight terminal initial seed P E block H hH
        Finset.univ hcover e x
      unfold StructuralModuleCores.left StructuralModuleCores.right at h
      rw [vertices_eq terminal E H kind hdecl, vertices_eq terminal E H kind hdecl] at h
      exact h

include hdecl in
/-- A bound for the original graph, without a saturation hypothesis. -/
theorem dataLink_weight_le (r : Roots) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ p ∈ (RootedModel.ofRGraph H).dataLink r, ∏ a ∈ p, x a) ≤
      elementary Finset.univ ((Q).mass x) 2 + (match block r with
        | none => 0
        | some e => (modules terminal initial seed e).correction ((Q).mass x) - D x e / 2) := by
  rw [← completedLink_weight terminal initial seed P E block H hH hcover kind hdecl r x]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (dataLink_subset terminal initial seed P E block H hH hcover kind hdecl r)
  exact fun p _ _ => Finset.prod_nonneg fun a _ => hx a

end TuranUniversality.StructuralThree.ActualModuleLinkBounds
