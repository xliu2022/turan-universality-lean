module

public import TuranUniversality.StructuralThree.ActualPhysicalPatch
public import TuranUniversality.StructuralThree.PhysicalLinkPatchPolynomial
public import TuranUniversality.StructuralThree.SaturatedReservoirEdit

/-! # The retained-core graph has the exact signed patch polynomial -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualPhysicalPatch

open scoped BigOperators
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

theorem baselineLink_eq (hmodules : ∀ e, T.modules e = modules terminal initial seed e)
    (r : Roots) :
    (SaturatedReservoirEdit.presentation T kind).dataLink r =
      baselineLink terminal initial seed T.rootBlock kind r := by
  rw [SaturatedReservoirEdit.presentation_dataLink]
  unfold baselineLink
  cases T.rootBlock r with
  | none => rfl
  | some e => simp only [hmodules e]

theorem edgePolynomial_eq (hmodules : ∀ e, T.modules e = modules terminal initial seed e)
    (houter : RootShadow.IsOuter H) (z : Roots → ℝ) (x : Data → ℝ) :
    (graph terminal initial seed P T H hH hcover kind hdecl K).edgePolynomial (Sum.elim z x) =
      (ActualPhysicalCompletion.graph terminal initial seed P T H hH hcover kind hdecl).edgePolynomial
        (Sum.elim z x) -
      (ActualPhysicalCompletion.graph terminal initial seed P T H hH hcover kind hdecl).edgePolynomial
        (Sum.elim z (outsideWeight K x)) +
      (SaturatedReservoirEdit.presentation T kind).graph.edgePolynomial
        (Sum.elim z (outsideWeight K x)) := by
  have hi (y : Data → ℝ) : (ActualPhysicalCompletion.innerData H).edgePolynomial y = 0 := by
    change (∑ e ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ e,y a) = 0
    rw [(ActualRootedLinks.isOuter_iff_dataTriples_empty H).mp houter, Finset.sum_empty]
  rw [graph, model, TypedModel.edgePolynomial,
    ActualPhysicalCompletion.graph, ActualPhysicalCompletion.model, TypedModel.edgePolynomial,
    TypedModel.edgePolynomial, SaturatedPresentation.graph, SaturatedPresentation.model,
    TypedModel.edgePolynomial]
  simp_rw [dataLink, PhysicalLinkPatch.weight_eq,
    baselineLink_eq terminal initial seed T kind hmodules]
  rw [hi x, hi (outsideWeight K x)]
  simp only [SaturatedReservoirEdit.presentation, RGraph.edgePolynomial,
    Finset.sum_empty, add_zero, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end TuranUniversality.StructuralThree.ActualPhysicalPatch
