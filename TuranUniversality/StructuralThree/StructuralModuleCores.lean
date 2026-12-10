module

public import TuranUniversality.StructuralThree.StructuralTimeLinks
public import TuranUniversality.StructuralThree.StructuralPhysicalDefect
public import TuranUniversality.StructuralThree.MatchingCoreLinks

@[expose] public section

/-! # The seven completed module cores extracted from the source graph

All six matching cores and the time-star core use actual typed incidences.
Every observed relation pair in a module domain belongs to its completed
core. Their weighted identities deduct precisely the seven physical defects.
-/

namespace TuranUniversality.StructuralThree.StructuralModuleCores

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction
  DecodedGuardedPatterns DecodedMatchingRules RootedGraphSplit
  StructuralLocalCompiler StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

omit [Fintype Roots] in
theorem vertices_union (T U : Finset (Kind State terminal)) :
    vertices E (outer H) (T ∪ U) S =
      vertices E (outer H) T S ∪ vertices E (outer H) U S := by
  ext a
  simp only [mem_vertices, DecodedMatchingCatalogue.DeclaredIn, Finset.mem_union]
  aesop

noncomputable def left (e : Module) : Finset Data :=
  vertices E (outer H) (modules terminal initial seed e).leftTypes S

noncomputable def right (e : Module) : Finset Data :=
  vertices E (outer H) (modules terminal initial seed e).rightTypes S

local notation "JC" => jcMatching terminal initial seed P E block H hH S hcover
local notation "RC" => rcMatching terminal initial seed P E block H hH S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH S hcover
local notation "TS" => timeSystem terminal initial seed P E block H hH S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH S hcover
local notation "X" => left terminal initial seed E H S
local notation "Y" => right terminal initial seed E H S

noncomputable def core : Module → Finset (Finset Data) :=
  ![MatchingCoreLinks.core JC, MatchingCoreLinks.core RC, MatchingCoreLinks.core KC,
    (TS).toStarForest.pairs, MatchingCoreLinks.core (PS).J,
    MatchingCoreLinks.core (PS).F, MatchingCoreLinks.core (PS).G]

omit [Fintype Roots] in
theorem sides_disjoint (e : Module) : Disjoint (X e) (Y e) :=
  vertices_disjoint E (outer H) _ _ S (modules terminal initial seed e).disjoint

theorem time_right : Y 3 = (TS).H ∪ (TS).B :=
  vertices_union terminal E H S (timeHorizontals terminal) (outputs terminal)

theorem core_subset (e : Module) :
    core terminal initial seed P E block H hH S hcover e ⊆ ((X e) ∪ (Y e)).powersetCard 2 := by
  fin_cases e
  · exact MatchingCoreLinks.core_subset JC (sides_disjoint terminal initial seed E H S 0)
  · exact MatchingCoreLinks.core_subset RC (sides_disjoint terminal initial seed E H S 1)
  · exact MatchingCoreLinks.core_subset KC (sides_disjoint terminal initial seed E H S 2)
  · change (TS).toStarForest.pairs ⊆ ((TS).X ∪ Y 3).powersetCard 2
    rw [time_right terminal initial seed P E block H hH S hcover]
    exact (TS).toStarForest.pairs_subset
  · exact MatchingCoreLinks.core_subset (PS).J (sides_disjoint terminal initial seed E H S 4)
  · exact MatchingCoreLinks.core_subset (PS).F (sides_disjoint terminal initial seed E H S 5)
  · exact MatchingCoreLinks.core_subset (PS).G (sides_disjoint terminal initial seed E H S 6)

theorem core_weight (e : Module) (x : Data → ℝ) :
    (∑ p ∈ core terminal initial seed P E block H hH S hcover e, ∏ a ∈ p, x a) =
      ((∑ a ∈ X e, x a)^2 + (∑ b ∈ Y e, x b)^2 -
        moduleDefect terminal initial seed P E block H hH S hcover x e)/2 := by
  fin_cases e
  · exact MatchingCoreLinks.core_weight JC (sides_disjoint terminal initial seed E H S 0) x
  · exact MatchingCoreLinks.core_weight RC (sides_disjoint terminal initial seed E H S 1) x
  · exact MatchingCoreLinks.core_weight KC (sides_disjoint terminal initial seed E H S 2) x
  · change (∑ p ∈ (TS).toStarForest.pairs, ∏ a ∈ p, x a) =
      ((∑ a ∈ (TS).X, x a)^2 + (∑ b ∈ Y 3, x b)^2 - (TS).toStarForest.defect x)/2
    rw [time_right terminal initial seed P E block H hH S hcover]
    exact (TS).toStarForest.pairs_weight x
  · exact MatchingCoreLinks.core_weight (PS).J (sides_disjoint terminal initial seed E H S 4) x
  · exact MatchingCoreLinks.core_weight (PS).F (sides_disjoint terminal initial seed E H S 5) x
  · exact MatchingCoreLinks.core_weight (PS).G (sides_disjoint terminal initial seed E H S 6) x

omit [Fintype Roots] in
/-- A matching extracted from all cross-domain incidences contains every
observed relation pair in its completed two-sided link. -/
private theorem matching_pair_mem
    (T U : Finset (Kind State terminal)) (b : Block)
    (M : PartialMatching (vertices E (outer H) T S) (vertices E (outer H) U S))
    (hM : M.pairs = pairs E block (outer H) T U b S)
    {a c : Data} (ha : a ∈ vertices E (outer H) T S ∪ vertices E (outer H) U S)
    (hc : c ∈ vertices E (outer H) T S ∪ vertices E (outer H) U S)
    (hac : Relation block (outer H) b a c) : {a,c} ∈ MatchingCoreLinks.core M := by
  apply MatchingCoreLinks.pair_mem_core M (Relation block (outer H) b)
    (fun a c h => relation_symm block (outer H) b h) ?_ ha hc ?_ hac
  · intro a ha c hc hr
    rw [hM]
    exact (mem_pairs E block (outer H) T U b S (a,c)).mpr ⟨ha,hc,hr⟩
  · intro heq
    subst c
    exact RootShadow.adjacent_irrefl (outer H) a (relation_shadow block (outer H) b hac)

/-- This is inclusion for the original relation, not a legality claim
about simultaneously adding all missing permitted edges. -/
theorem actual_pair_mem_core (e : Module) {a c : Data}
    (ha : a ∈ X e ∪ Y e) (hc : c ∈ X e ∪ Y e)
    (hac : Relation block (outer H) (some e) a c) :
    {a,c} ∈ core terminal initial seed P E block H hH S hcover e := by
  fin_cases e
  · exact matching_pair_mem terminal E block H S _ _ _ JC rfl ha hc hac
  · exact matching_pair_mem terminal E block H S _ _ _ RC rfl ha hc hac
  · exact matching_pair_mem terminal E block H S _ _ _ KC rfl ha hc hac
  · change a ∈ (TS).X ∪ Y 3 at ha
    change c ∈ (TS).X ∪ Y 3 at hc
    rw [time_right terminal initial seed P E block H hH S hcover] at ha hc
    apply StructuralTimeLinks.actual_time_pairs_subset terminal initial seed P E block H hH S hcover
    exact (StructuralTimeLinks.mem_timePairs terminal initial seed P E block H hH S hcover _).mpr
      ⟨a,ha,c,hc,hac,rfl⟩
  · exact matching_pair_mem terminal E block H S _ _ _ (PS).J rfl ha hc hac
  · exact matching_pair_mem terminal E block H S _ _ _ (PS).F rfl ha hc hac
  · exact matching_pair_mem terminal E block H S _ _ _ (PS).G rfl ha hc hac

end TuranUniversality.StructuralThree.StructuralModuleCores
