module

public import TuranUniversality.StructuralThree.CylinderWindowLegality

@[expose] public section

/-! # Actual rooted avoidance for the finite physical cylinder

The empty inner graph has no endpoints.  Thus all endpoint and code
conditions of the complete rooted compiler follow from the constructed
physical presentation and the literal grid tables.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CylinderPhysicalModel DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)
variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool)

local notation "G" => SaturatedPresentation.graph (presentation L S hmodules phase ⟨∅, by simp⟩)
local notation "E" => codePairs S.codes

theorem isOuter : RootShadow.IsOuter G := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty, SaturatedPresentation.graph,
    ActualRootedLinks.ofRGraph_toRGraph]
  simp [SaturatedPresentation.model, TypedModel.model, TypedModel.links,
    Weighted.LinkData.model_dataTriples, presentation]

theorem outer_eq : RootedGraphSplit.outer G = G := by
  apply RGraph.ext
  ext e
  rw [RootedGraphSplit.mem_outer]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  obtain ⟨r, hr⟩ := L.isOuter S hmodules phase e he
  exact ⟨r, Finset.mem_toLeft.mpr hr⟩

theorem inner_edges_empty : (RootedGraphSplit.inner G).edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨r, hr⟩ := L.isOuter S hmodules phase e (RootedGraphSplit.inner_edges_subset G he)
  have hleft := ((GuardedEndpointModel.mem_innerPart G e).mp he).2
  have hmem := Finset.mem_toLeft.mpr hr
  simp only [hleft, Finset.notMem_empty] at hmem

theorem endpointData_empty : RootedGraphSplit.endpointData G = ∅ := by
  simp [RootedGraphSplit.endpointData, InnerEndpoints.endpoints, L.inner_edges_empty S hmodules phase]
  rfl

theorem rooted_free_of_grid (hq : 0 < Fintype.card Roots)
    {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty)
    (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
    (hlaw : ∀ R ∈ rules, L.GridTableLaw R.shape R.allowed) :
    RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily terminal initial seedFlag P E S.rootBlock rules) G := by
  apply (StructuralWindowCompiler.model_iff terminal initial seedFlag P E S.rootBlock rules G).mpr
  rw [L.outer_eq S hmodules phase]
  apply DecodedModelNormalization.of_conditions
  · exact RootedGraphSplit.endpointData_eq G
  · rintro ⟨f,hf⟩
    obtain ⟨e, he⟩ := hP
    have hh := hf e he
    rw [L.inner_edges_empty S hmodules phase] at hh
    exact Finset.notMem_empty _ hh
  · exact L.isOuter S hmodules phase
  · simp [RootShadowEndpointBridge.ShadowIndependent, L.endpointData_empty S hmodules phase]
  · simp [L.endpointData_empty S hmodules phase]
  · exact L.rules_free_of_grid S hmodules phase _ hq _ rules hlaw
  · intro a
    rw [L.graph_declared S hmodules phase _ hq]
    exact Finset.singleton_nonempty _

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
