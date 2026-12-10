module

public import TuranUniversality.StructuralThree.StructuralActualScore
public import TuranUniversality.StructuralThree.TypedModel
public import TuranUniversality.StructuralThree.EdgeLoss

/-!
# Literal completion of the seven actual physical links

The graph below adds the actual matching and time-star link cores, completes
the root triples and the declared codes, and keeps the data-only edges.
Its polynomial has an exact identity with the seven defects extracted from
the source graph.  The construction does not assert additional avoidance.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualPhysicalCompletion

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralPhysicalDefect StructuralActualScore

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

local notation "E" => codePairs T.codes
local notation "L" => ActualModuleLinkBounds.completedLink terminal initial seed
  P E T.rootBlock H hH hcover kind
local notation "D" => moduleDefect terminal initial seed P E T.rootBlock H hH Finset.univ hcover

include hdecl in
theorem link_uniform (r : Roots) (s : Finset Data) (hs : s ∈ L r) : s.card = 2 := by
  unfold ActualModuleLinkBounds.completedLink at hs
  cases hb : T.rootBlock r with
  | none =>
    rw [hb] at hs
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hs).1).2
  | some e =>
    rw [hb] at hs
    apply ModuleData.link_uniform _ _ _ _ s hs
    rw [← ActualModuleLinkBounds.domain_eq terminal initial seed E H kind hdecl]
    exact StructuralModuleCores.core_subset terminal initial seed P E T.rootBlock H hH
      Finset.univ hcover e

omit [Fintype Roots] [Fintype Data] in
def innerData (H : RGraph (Roots ⊕ Data) 3) : RGraph Data 3 where
  edges := (RootedModel.ofRGraph H).dataTriples
  uniform := (RootedModel.ofRGraph H).dataTriples_uniform

noncomputable def model : RootedModel Roots Data :=
  TypedModel.model T.codes kind L
    (link_uniform terminal initial seed P T H hH hcover kind hdecl) (innerData H)

noncomputable def graph : RGraph (Roots ⊕ Data) 3 :=
  (model terminal initial seed P T H hH hcover kind hdecl).toRGraph

include hdecl in
theorem edges_subset : H.edges ⊆ (graph terminal initial seed P T H hH hcover kind hdecl).edges := by
  have hm : (RootedModel.ofRGraph H).edges ⊆
      (model terminal initial seed P T H hH hcover kind hdecl).edges := by
    apply RootedModel.edges_subset_of_links
    · intro s hs
      simpa only [model, TypedModel.model, LinkData.model_rootTriples, TypedModel.links] using
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ s, (RootedModel.ofRGraph H).rootTriples_uniform s hs⟩
    · intro a
      simpa only [model, TypedModel.model, LinkData.model_rootLink, TypedModel.links] using
        ActualDeclaredScore.rootLink_subset_of_declared E H a (kind a) (hdecl a)
    · intro r
      simpa only [model, TypedModel.model, LinkData.model_dataLink, TypedModel.links] using
        ActualModuleLinkBounds.dataLink_subset terminal initial seed P E T.rootBlock H hH
          hcover kind hdecl r
    · simpa only [model, TypedModel.model, LinkData.model_dataTriples, TypedModel.links,
        innerData] using (Finset.Subset.refl (RootedModel.ofRGraph H).dataTriples)
  simpa only [RootedModel.toRGraph_ofRGraph, graph] using
    RootedModel.toRGraph_edges_mono (RootedModel.ofRGraph H) _ hm

include hdecl in
theorem oneRoot_weight (z : Roots → ℝ) (x : Data → ℝ) :
    (∑ r, z r * ∑ s ∈ L r, ∏ a ∈ s, x a) =
      rootMass z * elementary Finset.univ ((typePartition kind).mass x) 2 +
        (∑ e, blockMass T.rootBlock z e *
          (modules terminal initial seed e).correction ((typePartition kind).mass x)) -
        (∑ e, T.moduleWeight z e * D x e) / 2 := by
  simp_rw [ActualModuleLinkBounds.completedLink_weight terminal initial seed P E T.rootBlock
    H hH hcover kind hdecl, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : (∑ r, z r * (match T.rootBlock r with
      | none => 0
      | some e => (modules terminal initial seed e).correction
          ((typePartition kind).mass x) - D x e / 2)) =
      ∑ e, blockMass T.rootBlock z e * ((modules terminal initial seed e).correction
        ((typePartition kind).mass x) - D x e / 2) :=
    (sum_blockMass T.rootBlock z (fun e =>
      (modules terminal initial seed e).correction ((typePartition kind).mass x) - D x e / 2)).symm
  calc
    _ = rootMass z * elementary Finset.univ ((typePartition kind).mass x) 2 +
        ∑ e, blockMass T.rootBlock z e * ((modules terminal initial seed e).correction
          ((typePartition kind).mass x) - D x e / 2) := congrArg (_ + ·) hs
    _ = _ := by
      simp_rw [mul_sub, ← mul_div_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [ScalarData.moduleWeight, ScalarData.moduleRoots, blockMass]
      ring

include hdecl in
theorem edgePolynomial (hmodules : ∀ e, T.modules e = modules terminal initial seed e)
    (z : Roots → ℝ) (x : Data → ℝ) :
    (graph terminal initial seed P T H hH hcover kind hdecl).edgePolynomial (Sum.elim z x) =
      T.phi z ((typePartition kind).mass x) -
        (∑ e, T.moduleWeight z e * D x e) / 2 +
        (innerData H).edgePolynomial x := by
  rw [graph, model, TypedModel.edgePolynomial,
    oneRoot_weight terminal initial seed P T H hH hcover kind hdecl]
  rw [← macro_eq_phi terminal initial seed T hmodules]
  simp only [rawMacro, ActualDeclaredScore.codeCoefficient_matching]
  ring

include hdecl in
theorem outer_edgePolynomial (hmodules : ∀ e, T.modules e = modules terminal initial seed e)
    (houter : RootShadow.IsOuter H) (z : Roots → ℝ) (x : Data → ℝ) :
    (graph terminal initial seed P T H hH hcover kind hdecl).edgePolynomial (Sum.elim z x) =
      T.phi z ((typePartition kind).mass x) - (∑ e, T.moduleWeight z e * D x e) / 2 := by
  rw [edgePolynomial terminal initial seed P T H hH hcover kind hdecl hmodules]
  have he : (innerData H).edgePolynomial x = 0 := by
    change (∑ s ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ s, x a) = 0
    rw [ActualRootedLinks.isOuter_iff_dataTriples_empty H |>.mp houter]
    exact Finset.sum_empty
  rw [he, add_zero]

noncomputable def loss (z : Roots → ℝ) (x : Data → ℝ) : ℝ :=
  (graph terminal initial seed P T H hH hcover kind hdecl).missingEdgeWeight H (Sum.elim z x)

theorem loss_nonneg (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    0 ≤ loss terminal initial seed P T H hH hcover kind hdecl z x :=
  RGraph.missingEdgeWeight_nonneg _ _ _ (by
    intro v
    cases v with
    | inl r => exact hz r
    | inr a => exact hx a)

theorem loss_eq_sub (z : Roots → ℝ) (x : Data → ℝ) :
    loss terminal initial seed P T H hH hcover kind hdecl z x =
      (graph terminal initial seed P T H hH hcover kind hdecl).edgePolynomial (Sum.elim z x) -
        H.edgePolynomial (Sum.elim z x) :=
  RGraph.missingEdgeWeight_eq_sub _ _
    (edges_subset terminal initial seed P T H hH hcover kind hdecl) _

end TuranUniversality.StructuralThree.ActualPhysicalCompletion
