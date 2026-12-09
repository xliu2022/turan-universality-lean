module

public import TuranUniversality.StructuralThree.ModuleRelations
public import TuranUniversality.StructuralThree.TypedModel

@[expose] public section

/-! # The actual three-graph and its exact physical score

Each module has an actual matching or star forest. The graph retains every
data vertex and the entire supplied inner graph. Counting its actual edges
gives the V5 macro polynomial minus the weighted sum of physical defects.
Local causal legality and the later classification are separate obligations.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w t c

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- Finite physical data with a chosen type for every data vertex, without any
conclusion about its score or its legality as an automaton presentation.
`TypedDeclarations` proves actual unique declarations when the root set is nonempty. -/
structure SaturatedPresentation (S : ScalarData Roots Kinds Modules)
    (Data : Type t) (Components : Type c) [Fintype Data] [DecidableEq Data]
    [Fintype Components] where
  kind : Data → Kinds
  relation : ∀ e, ModuleRelation (S.modules e) (typePartition kind) Components
  inner : RGraph Data 3

namespace SaturatedPresentation

variable {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

/-- Unindexed roots use the different-type baseline; indexed roots use the
actual completed link of their assigned relation. -/
def dataLink (P : SaturatedPresentation S Data Components) (r : Roots) :
    Finset (Finset Data) :=
  match S.rootBlock r with
  | none => (typePartition P.kind).crossPairs
  | some e => (P.relation e).link

omit [Fintype Modules] [DecidableEq Modules] in
theorem dataLink_uniform (P : SaturatedPresentation S Data Components)
    (r : Roots) (p : Finset Data) (hp : p ∈ P.dataLink r) : p.card = 2 := by
  unfold dataLink at hp
  cases he : S.rootBlock r with
  | none =>
    rw [he] at hp
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
  | some e =>
    rw [he] at hp
    exact (P.relation e).link_uniform p hp

/-- The concrete saturated graph, on the original root and data carrier. -/
def model (P : SaturatedPresentation S Data Components) : RootedModel Roots Data :=
  TypedModel.model S.codes P.kind P.dataLink P.dataLink_uniform P.inner

noncomputable def weightedDefect (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) : ℝ :=
  (∑ e, S.moduleWeight z e * (P.relation e).defect x) / 2

theorem weightedDefect_nonneg (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) :
    0 ≤ P.weightedDefect z x := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (Finset.sum_nonneg fun r _ => hz r) ((P.relation e).defect_nonneg x)

omit [Fintype Modules] [DecidableEq Modules] in
theorem dataLink_weight (P : SaturatedPresentation S Data Components)
    (r : Roots) (x : Data → ℝ) :
    (∑ p ∈ P.dataLink r, ∏ d ∈ p, x d) =
      elementary Finset.univ ((typePartition P.kind).mass x) 2 +
        (match S.rootBlock r with
         | none => 0
         | some e => (S.modules e).correction ((typePartition P.kind).mass x) -
             (P.relation e).defect x / 2) := by
  unfold dataLink
  cases S.rootBlock r with
  | none =>
    simpa only [add_zero, TypePartition.crossWeight] using
      (typePartition P.kind).crossWeight_eq x
  | some e =>
    rw [(P.relation e).link_weight x]
    ring

/-- Aggregate actual one-root edges over the assigned root blocks. -/
theorem sum_dataLink_weight (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) :
    (∑ r, z r * ∑ p ∈ P.dataLink r, ∏ d ∈ p, x d) =
      rootMass z * elementary Finset.univ ((typePartition P.kind).mass x) 2 +
        S.correction z ((typePartition P.kind).mass x) - P.weightedDefect z x := by
  simp_rw [P.dataLink_weight, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum : (∑ r, z r * (match S.rootBlock r with
      | none => 0
      | some e => (S.modules e).correction ((typePartition P.kind).mass x) -
          (P.relation e).defect x / 2)) =
      ∑ e, S.moduleWeight z e * ((S.modules e).correction
        ((typePartition P.kind).mass x) - (P.relation e).defect x / 2) :=
    (S.sum_moduleWeight z (fun e => (S.modules e).correction
      ((typePartition P.kind).mass x) - (P.relation e).defect x / 2)).symm
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  unfold rootMass ScalarData.correction weightedDefect
  ring

/-- Exact V5 score for the actual saturated three-graph. This identity holds
for arbitrary signed root and data weights. -/
theorem edgePolynomial (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
        P.inner.edgePolynomial x := by
  rw [model, TypedModel.edgePolynomial, P.sum_dataLink_weight]
  unfold ScalarData.phi
  ring

omit [Fintype Modules] [DecidableEq Modules] in
/-- Compatible observed links form a genuine subgraph of this saturation. -/
theorem edges_subset (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges) :
    M.edges ⊆ P.model.edges :=
  TypedModel.edges_subset S.codes P.kind P.dataLink P.dataLink_uniform P.inner
    M hcode hlinks hinner

/-- The raw score bounds every compatible unsaturated presentation. -/
theorem edgePolynomial_le (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
        P.inner.edgePolynomial x := by
  rw [← P.edgePolynomial]
  apply RGraph.edgePolynomial_mono _ _
    (M.toRGraph_edges_mono _ (P.edges_subset M hcode hlinks hinner))
  intro v
  cases v with
  | inl r => exact hz r
  | inr d => exact hx d

theorem edgePolynomial_le_phi_add_inner (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) ≤
      S.phi z ((typePartition P.kind).mass x) + P.inner.edgePolynomial x := by
  rw [P.edgePolynomial]
  linarith [P.weightedDefect_nonneg z x hz]

end SaturatedPresentation

end TuranUniversality.StructuralThree
