module

public import TuranUniversality.StructuralThree.TypedDeclarations
public import TuranUniversality.StructuralThree.ActualCodeCompletion
public import TuranUniversality.StructuralThree.DecodedGuardedPatterns
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Finite diffuse reservoirs as actual rooted graphs

Every physical type has `n` distinct slots. There are no matching pairs
and no inner triples. The ordinary module links retain their two complete
side links and their outside baseline. The resulting actual graph has
score equal to the macro polynomial minus an explicit error divided by
`n`. Legality for a particular finite grammar is proved separately.
-/

namespace TuranUniversality.StructuralThree.FiniteReservoirModel

open scoped BigOperators Topology
open Weighted Filter

set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

def emptyMatching {Data : Type t} [DecidableEq Data] (X Y : Finset Data) :
    PartialMatching X Y where
  pairs := ∅
  left_mem := by simp
  right_mem := by simp
  left_injective := by simp [Set.InjOn]
  right_injective := by simp [Set.InjOn]

abbrev Data (Kinds : Type v) (n : ℕ) := Kinds × Fin n

def presentation (S : ScalarData Roots Kinds Modules) (n : ℕ) :
    SaturatedPresentation S (Data Kinds n) Unit where
  kind := Prod.fst
  relation e := .matching (emptyMatching
    ((S.modules e).leftVertices (typePartition Prod.fst))
    ((S.modules e).rightVertices (typePartition Prod.fst)))
  inner := ⟨∅, by simp⟩

def graph (S : ScalarData Roots Kinds Modules) (n : ℕ) : RGraph (Roots ⊕ Data Kinds n) 3 :=
  (presentation S n).model.toRGraph

noncomputable def weights (n : ℕ) (y : Kinds → ℝ) (d : Data Kinds n) : ℝ := y d.1 / n

theorem block_sum (n : ℕ) (f : Kinds → ℝ) (A : Kinds) :
    (∑ d ∈ (typePartition (Prod.fst : Data Kinds n → Kinds)).block A, f d.1) = n*f A := by
  simp [typePartition, Finset.sum_filter, Fintype.sum_prod_type]

theorem mass (n : ℕ) (hn : 0 < n) (y : Kinds → ℝ) :
    (typePartition (Prod.fst : Data Kinds n → Kinds)).mass (weights n y) = y := by
  funext A
  rw [TypePartition.mass]
  change (∑ d ∈ (typePartition (Prod.fst : Data Kinds n → Kinds)).block A,
    (fun a => y a / n) d.1) = y A
  rw [block_sum n (fun a => y a / n) A]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

theorem total_mass (n : ℕ) (hn : 0 < n) (y : Kinds → ℝ) :
    (∑ d : Data Kinds n, weights n y d) = ∑ A, y A := by
  rw [← typeMass_mass Prod.fst, mass n hn y]
  rfl

omit [DecidableEq Roots] in
theorem probability (n : ℕ) (hn : 0 < n) (z : Roots → ℝ) (y : Kinds → ℝ)
    (hp : ProbabilityWeights (Sum.elim z y)) :
    ProbabilityWeights (Sum.elim z (weights n y)) := by
  refine ⟨?_, ?_⟩
  · intro v
    cases v with
    | inl r => exact hp.1 (Sum.inl r)
    | inr d => exact div_nonneg (hp.1 (Sum.inr d.1)) (Nat.cast_nonneg n)
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [total_mass n hn]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hp.2

theorem square_sum (n : ℕ) (hn : 0 < n) (y : Kinds → ℝ) (T : Finset Kinds) :
    (∑ d ∈ verticesOfTypes (typePartition (Prod.fst : Data Kinds n → Kinds)) T,
      (weights n y d)^2) = (∑ A ∈ T, (y A)^2)/n := by
  rw [sum_verticesOfTypes, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  change (∑ d ∈ (typePartition (Prod.fst : Data Kinds n → Kinds)).block A,
    (fun a => (y a / n)^2) d.1) = (y A)^2/n
  rw [block_sum n (fun a => (y a / n)^2) A]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp

noncomputable def errorCoefficient (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) : ℝ :=
  (∑ e, S.moduleWeight z e *
    ((∑ A ∈ (S.modules e).leftTypes, (y A)^2) +
      ∑ A ∈ (S.modules e).rightTypes, (y A)^2))/2

omit [Fintype Modules] [DecidableEq Modules] in
theorem relation_defect (S : ScalarData Roots Kinds Modules) (n : ℕ) (hn : 0 < n)
    (y : Kinds → ℝ) (e : Modules) :
    ((presentation S n).relation e).defect (weights n y) =
      ((∑ A ∈ (S.modules e).leftTypes, (y A)^2) +
        ∑ A ∈ (S.modules e).rightTypes, (y A)^2)/n := by
  simp only [presentation, ModuleRelation.defect, PartialMatching.defect, emptyMatching,
    PartialMatching.leftMatched, PartialMatching.rightMatched, Finset.image_empty,
    Finset.sdiff_empty, Finset.sum_empty, zero_add]
  rw [ModuleData.leftVertices, ModuleData.rightVertices, square_sum n hn, square_sum n hn]
  ring

theorem weightedDefect (S : ScalarData Roots Kinds Modules) (n : ℕ) (hn : 0 < n)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    (presentation S n).weightedDefect z (weights n y) = errorCoefficient S z y / n := by
  simp only [SaturatedPresentation.weightedDefect, relation_defect S n hn,
    ← mul_div_assoc, ← Finset.sum_div, errorCoefficient]
  ring

/-- The finite reservoir error is an exact count of the actual missing
incidences, with no optimization or graph-legality hypothesis. -/
theorem edgePolynomial (S : ScalarData Roots Kinds Modules) (n : ℕ) (hn : 0 < n)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    (graph S n).edgePolynomial (Sum.elim z (weights n y)) =
      S.phi z y - errorCoefficient S z y / n := by
  rw [graph, SaturatedPresentation.edgePolynomial]
  change S.phi z ((typePartition Prod.fst).mass (weights n y)) -
    (presentation S n).weightedDefect z (weights n y) +
    (presentation S n).inner.edgePolynomial (weights n y) = _
  rw [mass n hn, weightedDefect S n hn]
  simp [presentation, RGraph.edgePolynomial]

theorem score_tendsto (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    Tendsto (fun n => (graph S (n+1)).edgePolynomial (Sum.elim z (weights (n+1) y)))
      atTop (𝓝 (S.phi z y)) := by
  simp_rw [edgePolynomial S _ (Nat.succ_pos _)]
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_const_div_atTop_nhds_zero_nat (errorCoefficient S z y))
  simpa only [sub_zero] using tendsto_const_nhds.sub h

omit [Fintype Modules] [DecidableEq Modules] in
theorem declared (S : ScalarData Roots Kinds Modules) (n : ℕ)
    (hq : 0 < Fintype.card Roots) (d : Data Kinds n) :
    GuardedRootCode.candidates (codePairs S.codes) (graph S n) d = {d.1} := by
  rw [← ActualCodeCompletion.candidates_bridge, graph,
    ActualRootedLinks.ofRGraph_toRGraph]
  change CodeCandidates.candidates (CodeCandidates.matchingCode S.codes)
    ((presentation S n).model.rootLink d) = {d.1}
  rw [CodeCandidates.matching_candidates_eq]
  exact (presentation S n).model_declared hq d

omit [Fintype Modules] [DecidableEq Modules] in
theorem isOuter (S : ScalarData Roots Kinds Modules) (n : ℕ) :
    RootShadow.IsOuter (graph S n) := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty, graph,
    ActualRootedLinks.ofRGraph_toRGraph]
  simp [SaturatedPresentation.model, TypedModel.model, TypedModel.links,
    Weighted.LinkData.model_dataTriples, presentation]

omit [Fintype Modules] [DecidableEq Modules] in
theorem dataLink (S : ScalarData Roots Kinds Modules) (n : ℕ) (r : Roots) :
    (RootedModel.ofRGraph (graph S n)).dataLink r = (presentation S n).dataLink r := by
  simp [graph, SaturatedPresentation.model, TypedModel.model, TypedModel.links,
    LinkData.model_dataLink]

theorem vertex_mem_iff (n : ℕ) (T : Finset Kinds) (a : Data Kinds n) :
    a ∈ verticesOfTypes (typePartition Prod.fst) T ↔ a.1 ∈ T := by
  simp

omit [Fintype Modules] [DecidableEq Modules] in
/-- A reservoir has no actual incidence between opposite sides of one
module. The same-side cliques do not create a physical matching pair. -/
theorem no_cross_relation (S : ScalarData Roots Kinds Modules) (n : ℕ)
    (e : Modules) {a b : Data Kinds n}
    (ha : a.1 ∈ (S.modules e).leftTypes) (hb : b.1 ∈ (S.modules e).rightTypes) :
    ¬ DecodedGuardedPatterns.Relation S.rootBlock (graph S n) (some e) a b := by
  rintro ⟨r, hr, hedge⟩
  have hpair := (ActualRootedLinks.dataPair_mem (graph S n) r a b).mpr hedge
  rw [dataLink] at hpair
  simp only [SaturatedPresentation.dataLink, hr, presentation, ModuleRelation.link,
    ModuleData.matchedLink_eq, emptyMatching, unorderedPairs, Finset.image_empty,
    Finset.union_empty] at hpair
  have ha' : a ∈ (S.modules e).leftVertices (typePartition Prod.fst) :=
    (vertex_mem_iff n _ a).mpr ha
  have hb' : b ∈ (S.modules e).rightVertices (typePartition Prod.fst) :=
    (vertex_mem_iff n _ b).mpr hb
  have hdisj := (S.modules e).disjoint_left_right (typePartition (Prod.fst : Data Kinds n → Kinds))
  rcases Finset.mem_union.mp hpair with hpair | hpair
  · rcases Finset.mem_union.mp hpair with hout | hleft
    · apply (Finset.mem_sdiff.mp hout).2
      refine Finset.mem_powersetCard.mpr ⟨?_, (S.modules e).outsidePairs_uniform _ _ hout⟩
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_union_left _ ha'
      · exact Finset.mem_union_right _ hb'
    · exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_powersetCard.mp hleft).1 (by simp)) hb'
  · exact Finset.disjoint_left.mp hdisj ha'
      ((Finset.mem_powersetCard.mp hpair).1 (by simp))

theorem type_ne_of_cross_pair (n : ℕ) {a b : Data Kinds n}
    (hp : {a,b} ∈ (typePartition Prod.fst).crossPairs) : a.1 ≠ b.1 := by
  intro hab
  apply Finset.disjoint_left.mp
    ((typePartition (Prod.fst : Data Kinds n → Kinds)).cross_disjoint_within a.1) hp
  refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2⟩
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp
  · simpa using hab.symm

omit [Fintype Modules] [DecidableEq Modules] in
theorem relation_same_type_domain (S : ScalarData Roots Kinds Modules) (n : ℕ)
    (b : Option Modules) {a c : Data Kinds n} (hac : a.1 = c.1)
    (hrel : DecodedGuardedPatterns.Relation S.rootBlock (graph S n) b a c) :
    ∃ e, b = some e ∧ a.1 ∈ (S.modules e).leftTypes ∪ (S.modules e).rightTypes := by
  obtain ⟨r, hr, hedge⟩ := hrel
  have hpair := (ActualRootedLinks.dataPair_mem (graph S n) r a c).mpr hedge
  rw [dataLink] at hpair
  cases b with
  | none =>
    simp only [SaturatedPresentation.dataLink, hr, presentation] at hpair
    exact False.elim (type_ne_of_cross_pair n hpair hac)
  | some e =>
    refine ⟨e, rfl, ?_⟩
    simp only [SaturatedPresentation.dataLink, hr, presentation, ModuleRelation.link,
      ModuleData.matchedLink_eq, emptyMatching, unorderedPairs, Finset.image_empty,
      Finset.union_empty] at hpair
    rcases Finset.mem_union.mp hpair with hpair | hright
    · rcases Finset.mem_union.mp hpair with hout | hleft
      · exact False.elim (type_ne_of_cross_pair n (Finset.mem_sdiff.mp hout).1 hac)
      · exact Finset.mem_union_left _ ((vertex_mem_iff n _ a).mp
          ((Finset.mem_powersetCard.mp hleft).1 (by simp)))
    · exact Finset.mem_union_right _ ((vertex_mem_iff n _ a).mp
        ((Finset.mem_powersetCard.mp hright).1 (by simp)))

end TuranUniversality.StructuralThree.FiniteReservoirModel
