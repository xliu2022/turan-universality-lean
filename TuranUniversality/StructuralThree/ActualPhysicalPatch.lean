module

public import TuranUniversality.StructuralThree.ActualPhysicalCompletion
public import TuranUniversality.StructuralThree.ActualPhysicalLinkEdit
public import TuranUniversality.StructuralThree.RootedEditIdentity

/-!
# Retaining a named actual core and erasing exterior physical relations

This finite graph keeps all completed edges touching the named core and
uses the diffuse baseline for pairs wholly outside.  Its actual symmetric
difference from the physical completion is bounded using the unchanged
exterior weights, including the missing time co-leaf pairs.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualPhysicalPatch

open scoped BigOperators symmDiff
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler PhysicalSubcoreExterior ActualPhysicalLinkEdit

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (T : ScalarData Roots (Kind State terminal) Module)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (rootedFamily terminal initial seed P (codePairs T.codes) T.rootBlock) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs T.codes) (outer H) a = {kind a})
  (K : Finset Data)

local notation "L" => ActualModuleLinkBounds.completedLink terminal initial seed
  P (codePairs T.codes) T.rootBlock H hH hcover kind
local notation "B" => baselineLink terminal initial seed T.rootBlock kind

theorem baseline_uniform (r : Roots) (q : Finset Data) (hq : q ∈ B r) : q.card = 2 := by
  unfold baselineLink at hq
  cases hb : T.rootBlock r with
  | none =>
    rw [hb] at hq
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hq).1).2
  | some e =>
    rw [hb] at hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ModuleData.outsidePairs_uniform _ _ q hq
    · rcases Finset.mem_union.mp hq with hq | hq <;>
        exact (Finset.mem_powersetCard.mp hq).2

noncomputable def dataLink (r : Roots) : Finset (Finset Data) :=
  PhysicalLinkPatch.patch (L r) (B r) K

include hdecl in
theorem dataLink_uniform (r : Roots) (q : Finset Data)
    (hq : q ∈ dataLink terminal initial seed P T H hH hcover kind K r) : q.card = 2 :=
  PhysicalLinkPatch.patch_uniform (L r) (B r) K
    (ActualPhysicalCompletion.link_uniform terminal initial seed P T H hH hcover kind hdecl r)
    (baseline_uniform terminal initial seed T kind r) q hq

noncomputable def model : RootedModel Roots Data :=
  TypedModel.model T.codes kind (dataLink terminal initial seed P T H hH hcover kind K)
    (dataLink_uniform terminal initial seed P T H hH hcover kind hdecl K)
    (ActualPhysicalCompletion.innerData H)

noncomputable def graph : RGraph (Roots ⊕ Data) 3 :=
  (model terminal initial seed P T H hH hcover kind hdecl K).toRGraph

theorem edge_edit_le (z : Roots → ℝ) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hz : ∀ r,0 ≤ z r) (hx : ∀ a,0 ≤ x a)
    (hdom : ∀ e a, a ∈ (modules terminal initial seed e).domain (typePartition kind) →
      outsideWeight K x a ≤ ω) :
    ((ActualPhysicalCompletion.graph terminal initial seed P T H hH hcover kind hdecl).edgeSymmDifference
      (graph terminal initial seed P T H hH hcover kind hdecl K)).edgePolynomial (Sum.elim z x) ≤
        2*ω*(∑ r,z r)*(∑ a,outsideWeight K x a) := by
  let G := ActualPhysicalCompletion.graph terminal initial seed P T H hH hcover kind hdecl
  let J := graph terminal initial seed P T H hH hcover kind hdecl K
  have h3 : (RootedModel.ofRGraph G).rootTriples = (RootedModel.ofRGraph J).rootTriples := by
    simp [G,J,ActualPhysicalCompletion.graph,ActualPhysicalCompletion.model,graph,model,
      TypedModel.model,TypedModel.links]
  have h2 : ∀ a, (RootedModel.ofRGraph G).rootLink a = (RootedModel.ofRGraph J).rootLink a := by
    intro a
    simp [G,J,ActualPhysicalCompletion.graph,ActualPhysicalCompletion.model,graph,model,
      TypedModel.model,TypedModel.links]
  have h0 : (RootedModel.ofRGraph G).dataTriples = (RootedModel.ofRGraph J).dataTriples := by
    simp [G,J,ActualPhysicalCompletion.graph,ActualPhysicalCompletion.model,graph,model,
      TypedModel.model,TypedModel.links]
  have h1 (r : Roots) :
      (∑ q ∈ (RootedModel.ofRGraph G).dataLink r ∆ (RootedModel.ofRGraph J).dataLink r,
        ∏ a ∈ q,x a) ≤ 2*ω*∑ a,outsideWeight K x a := by
    simp only [G,J,ActualPhysicalCompletion.graph,ActualPhysicalCompletion.model,graph,model,
      ActualRootedLinks.ofRGraph_toRGraph,TypedModel.model,LinkData.model_dataLink,TypedModel.links,
      dataLink]
    rw [PhysicalLinkPatch.edit_weight_eq]
    exact completedLink_edit_le terminal initial seed P (codePairs T.codes) T.rootBlock
      H hH hcover kind hdecl r (outsideWeight K x) ω hω (outsideWeight_nonneg K x hx) hdom
  change (G.edgeSymmDifference J).edgePolynomial _ ≤ _
  rw [RootedEditIdentity.polynomial_of_same_codes G J h3 h2]
  simp only [h0, Finset.symmDiff_def, Finset.sdiff_self, Finset.union_empty, Finset.sum_empty, add_zero]
  calc
    _ ≤ ∑ r,z r*(2*ω*∑ a,outsideWeight K x a) := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (h1 r) (hz r)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem edge_edit_le_probability (z : Roots → ℝ) (x : Data → ℝ) (ω : ℝ)
    (hω : 0 ≤ ω) (hp : ProbabilityWeights (Sum.elim z x))
    (hdom : ∀ e a, a ∈ (modules terminal initial seed e).domain (typePartition kind) →
      outsideWeight K x a ≤ ω) :
    ((ActualPhysicalCompletion.graph terminal initial seed P T H hH hcover kind hdecl).edgeSymmDifference
      (graph terminal initial seed P T H hH hcover kind hdecl K)).edgePolynomial (Sum.elim z x) ≤ 2*ω := by
  have hz := fun r => hp.1 (.inl r)
  have hx := fun a => hp.1 (.inr a)
  have hr : 0 ≤ ∑ r,z r := Finset.sum_nonneg fun r _ => hz r
  have hd : 0 ≤ ∑ a,x a := Finset.sum_nonneg fun a _ => hx a
  have hm : (∑ r,z r)+(∑ a,x a) = 1 := by
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hp.2
  have hr1 : (∑ r,z r) ≤ 1 := by linarith
  have he1 : (∑ a,outsideWeight K x a) ≤ 1 :=
    (outsideWeight_sum_le K x hx).trans (by linarith)
  have he0 : 0 ≤ ∑ a,outsideWeight K x a :=
    Finset.sum_nonneg fun a _ => outsideWeight_nonneg K x hx a
  have hprod : (∑ r,z r)*(∑ a,outsideWeight K x a) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left he1 hr]
  have h := edge_edit_le terminal initial seed P T H hH hcover kind hdecl K z x ω hω hz hx hdom
  nlinarith [mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hω)]

end TuranUniversality.StructuralThree.ActualPhysicalPatch
