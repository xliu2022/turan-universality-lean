module

public import TuranUniversality.StructuralThree.ModuleReservoirEdit
public import TuranUniversality.StructuralThree.RootedEditIdentity
public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics

@[expose] public section

/-! # Original-carrier edits to the diffuse reservoir template

Only actual matching incidences, co-leaf pairs and inner triples are changed.
The estimate retains the original root and data weights. It requires small
atoms only in physical module domains, and never in neutral classes.
-/

namespace TuranUniversality.StructuralThree.SaturatedReservoirEdit

open Weighted ModuleReservoirEdit
open scoped BigOperators symmDiff

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules Data Components : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def presentation (S : ScalarData Roots Kinds Modules) (kind : Data → Kinds) :
    SaturatedPresentation S Data Unit where
  kind := kind
  relation e := .matching (FiniteReservoirModel.emptyMatching
    ((S.modules e).leftVertices (typePartition kind))
    ((S.modules e).rightVertices (typePartition kind)))
  inner := ⟨∅,by simp⟩

def TwoLeaf {I : Finset Data} {M : ModuleData Kinds} {P : TypePartition I Kinds}
    (R : ModuleRelation M P Components) : Prop :=
  match R with
  | .matching _ => True
  | .time T => ∀ k, (T.leaves.block k).card ≤ 2

omit [Fintype Data] in
theorem relation_edit_le {I : Finset Data} {M : ModuleData Kinds}
    {P : TypePartition I Kinds} (R : ModuleRelation M P Components)
    (hR : TwoLeaf R) (x : Data → ℝ) (ω : ℝ) (hω : 0 ≤ ω)
    (hx : ∀ a, 0 ≤ x a) (hdom : ∀ a ∈ M.domain P, x a ≤ ω) :
    (∑ e ∈ R.link ∆ baseline M P, ∏ a ∈ e, x a) ≤ 2*ω * ∑ a ∈ I, x a := by
  have hX : ∀ a ∈ M.leftVertices P, x a ≤ ω :=
    fun a ha => hdom a (Finset.mem_union_left _ ha)
  have hY : ∀ a ∈ M.rightVertices P, x a ≤ ω :=
    fun a ha => hdom a (Finset.mem_union_right _ ha)
  cases R with
  | matching D =>
    have h := matching_edit_le M P D x ω hω hx hY
    have hn : 0 ≤ ω * ∑ a ∈ I, x a :=
      mul_nonneg hω (Finset.sum_nonneg (fun a _ => hx a))
    simp only [ModuleRelation.link]
    linarith
  | time T => exact time_edit_le M P T x ω hω hx hX hY hR

theorem presentation_dataLink (kind : Data → Kinds) (r : Roots) :
    (presentation S kind).dataLink r =
      match S.rootBlock r with
      | none => (typePartition kind).crossPairs
      | some e => baseline (S.modules e) (typePartition kind) := by
  unfold SaturatedPresentation.dataLink
  cases S.rootBlock r with
  | none => rfl
  | some e =>
    simp [presentation,ModuleRelation.link,ModuleData.matchedLink,ModuleData.link,
      ModuleData.matchingCore,ModuleReservoirEdit.baseline,FiniteReservoirModel.emptyMatching,unorderedPairs]

theorem dataLink_edit_le (P : SaturatedPresentation S Data Components)
    (hP : ∀ e, TwoLeaf (P.relation e)) (x : Data → ℝ)
    (ω : ℝ) (hω : 0 ≤ ω) (hx : ∀ a, 0 ≤ x a)
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition P.kind) → x a ≤ ω)
    (r : Roots) :
    (∑ e ∈ P.dataLink r ∆ (presentation S P.kind).dataLink r,
      ∏ a ∈ e, x a) ≤ 2*ω * ∑ a, x a := by
  rw [presentation_dataLink]
  unfold SaturatedPresentation.dataLink
  cases h : S.rootBlock r with
  | none =>
    simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hω)
      (Finset.sum_nonneg (fun a _ => hx a))
  | some e => exact relation_edit_le (P.relation e) (hP e) x ω hω hx (hdom e)

theorem edge_edit_le (P : SaturatedPresentation S Data Components)
    (hP : ∀ e, TwoLeaf (P.relation e)) (z : Roots → ℝ) (x : Data → ℝ)
    (ω : ℝ) (hω : 0 ≤ ω) (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition P.kind) → x a ≤ ω) :
    (P.graph.edgeSymmDifference (presentation S P.kind).graph).edgePolynomial (Sum.elim z x)
      ≤ 2*ω * (∑ r, z r) * (∑ a, x a) + P.inner.edgePolynomial x := by
  have h3 : (RootedModel.ofRGraph P.graph).rootTriples =
      (RootedModel.ofRGraph (presentation S P.kind).graph).rootTriples := by
    simp [SaturatedPresentation.graph,SaturatedPresentation.model,TypedModel.model,
      TypedModel.links]
  have h2 : ∀ a, (RootedModel.ofRGraph P.graph).rootLink a =
      (RootedModel.ofRGraph (presentation S P.kind).graph).rootLink a := by
    intro a
    simp [SaturatedPresentation.graph,SaturatedPresentation.model,TypedModel.model,
      TypedModel.links,presentation]
  rw [RootedEditIdentity.polynomial_of_same_codes _ _ h3 h2]
  have hinner : (∑ e ∈ (RootedModel.ofRGraph P.graph).dataTriples ∆
      (RootedModel.ofRGraph (presentation S P.kind).graph).dataTriples,
      ∏ a ∈ e, x a) = P.inner.edgePolynomial x := by
    simp [SaturatedPresentation.graph,SaturatedPresentation.model,TypedModel.model,
      TypedModel.links,presentation,RGraph.edgePolynomial,Finset.symmDiff_def]
  rw [hinner]
  apply add_le_add_left
  simp_rw [SaturatedPresentation.graph_dataLink]
  calc
    _ ≤ ∑ r, z r * (2*ω * ∑ a, x a) := Finset.sum_le_sum (fun r _ =>
      mul_le_mul_of_nonneg_left (dataLink_edit_le P hP x ω hω hx hdom r) (hz r))
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem edge_edit_le_probability (P : SaturatedPresentation S Data Components)
    (hP : ∀ e, TwoLeaf (P.relation e)) (z : Roots → ℝ) (x : Data → ℝ)
    (ω : ℝ) (hω : 0 ≤ ω) (hx : ProbabilityWeights (Sum.elim z x))
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition P.kind) → x a ≤ ω) :
    (P.graph.edgeSymmDifference (presentation S P.kind).graph).edgePolynomial (Sum.elim z x)
      ≤ 2*ω + P.inner.edgePolynomial x := by
  have hz := fun r => hx.1 (Sum.inl r)
  have hy := fun a => hx.1 (Sum.inr a)
  have hr : 0 ≤ ∑ r, z r := Finset.sum_nonneg (fun r _ => hz r)
  have hd : 0 ≤ ∑ a, x a := Finset.sum_nonneg (fun a _ => hy a)
  have htotal : (∑ r, z r) + ∑ a, x a = 1 := by
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hx.2
  have hr1 : (∑ r, z r) ≤ 1 := by linarith
  have hd1 : (∑ a, x a) ≤ 1 := by linarith
  have hp : (∑ r, z r) * (∑ a, x a) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hd1 hr]
  have h := edge_edit_le P hP z x ω hω hz hy hdom
  nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hω)]

end TuranUniversality.StructuralThree.SaturatedReservoirEdit
