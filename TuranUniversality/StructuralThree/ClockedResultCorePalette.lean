module

public import TuranUniversality.StructuralThree.ClockedCoreCompletion
public import TuranUniversality.StructuralThree.ClockedResultPhysicalCompletion
public import TuranUniversality.StructuralThree.SupportEdgeLoss

/-!
# Exact finite core palettes in sufficiently good actual terminal leaves

All vertices and weights below belong to the original terminal carrier.
The loss bound and a positive coordinate floor force every canonical
core edge to be present; the signed closure identity already excludes
every forbidden core edge.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective Weighted ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

theorem graph_mem_original (e : Finset (p.Roots ⊕ Carrier p β R)) :
    e ∈ (graph p β R).edges ↔
      e.image (Sum.map id (toOriginal p β R)) ∈ R.outerGraph.edges := by
  change e ∈ (ActualDeclaredNormalization.declaredGraph (codePairs p.scalar.codes)
    (OrdinaryDecoratedSupport.graph R)).edges ↔ _
  simp only [ActualDeclaredNormalization.declaredGraph, RootedDataEmbedding.mem_graph,
    ActualDeclaredNormalization.splitGraph, RootedDataEmbedding.mem_graph,
    OrdinaryDecoratedSupport.graph, RootedDataRestriction.mem_graph]
  simp only [Finset.image_image]
  apply Iff.of_eq
  apply congrArg (fun s => s ∈ R.outerGraph.edges)
  apply Finset.image_congr
  intro v _
  cases v <;> rfl

variable (A : History p β) (C : Selection p β R A) (hC : C.HasBounds)

namespace Selection

variable {p β R A}

noncomputable def rootOriginalEmbedding : p.Roots ⊕ Core A ↪ p.Roots ⊕ Data where
  toFun := Sum.map id C.originalEmbedding
  inj' := by
    intro v w h
    cases v <;> cases w <;> simp_all only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, id_eq]
    exact C.originalEmbedding.injective h

noncomputable def originalCoreGraph : RGraph (p.Roots ⊕ Core A) 3 :=
  R.outerGraph.pullback C.rootOriginalEmbedding

local notation "f" => ClockedCoreCompletion.embedding p β (graph p β R) (graph_free p β R)
  (graph_covered p β R) (declaredKind p β R) A C.phase
  (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison

theorem declared_core_graph_eq : (graph p β R).pullback f = C.originalCoreGraph := by
  apply RGraph.ext
  ext e
  simp only [originalCoreGraph, RGraph.mem_pullback, Finset.map_eq_image,
    graph_mem_original, Finset.image_image]
  have hf : Sum.map id (toOriginal p β R) ∘ f = C.rootOriginalEmbedding := by
    funext v
    cases v <;> rfl
  rw [hf]

include hC in
theorem original_core_subset : C.originalCoreGraph.edges ⊆ (presentation p A C.phase).graph.edges := by
  rw [← C.declared_core_graph_eq]
  exact ClockedCoreCompletion.original_edges_subset p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R) (graph_isOuter p β R)
    A C.phase (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison (C.closed hC)

include hC in
/-- A deficit smaller than the cube of the original coordinate floor
forces all palette bits on the actual finite core. -/
theorem original_core_eq_of_gap (hgain : p.scalar.macroMaximum < R.score)
    (η : ℝ) (hη : 0 ≤ η)
    (hroot : ∀ r, η ≤ R.terminal.weights (.inl r))
    (hcore : ∀ i, η ≤ R.terminal.weights (.inr (C.originalEmbedding i)))
    (hgap : densityScore p β - R.score < η^3) :
    C.originalCoreGraph = (presentation p A C.phase).graph := by
  apply RGraph.ext
  apply Finset.Subset.antisymm (C.original_core_subset hC)
  intro e he
  rw [← C.declared_core_graph_eq]
  have hc := ClockedCoreCompletion.graph_eq p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R) (graph_isOuter p β R)
    A C.phase (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison (C.closed hC)
  change (physicalCompletion p β R).pullback f = (presentation p A C.phase).graph at hc
  have hec : e ∈ ((physicalCompletion p β R).pullback f).edges := by
    rw [hc]
    exact he
  obtain ⟨hcard,hec⟩ := (RGraph.mem_pullback _ f e).mp hec
  apply (RGraph.mem_pullback _ f e).mpr
  refine ⟨hcard, ?_⟩
  by_contra hn
  have hprod := (physicalCompletion p β R).missing_product_le_loss (graph p β R)
    (originalDeclaredWeight p β R) (originalDeclaredWeight_nonneg p β R) (e.map f) hec hn
  have hcut : η^3 ≤ ∏ v ∈ e.map f, originalDeclaredWeight p β R v := by
    calc
      η^3 = ∏ _v ∈ e.map f, η := by simp [hcard]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => hη)
        intro v hv
        obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
        cases w with
        | inl r => exact hroot r
        | inr i => exact hcore i
  have hloss := originalPhysicalCompletionLoss_le_deficit p β R A C hC hgain
  change (∏ v ∈ e.map f, originalDeclaredWeight p β R v) ≤ originalPhysicalCompletionLoss p β R at hprod
  linarith

end Selection

end TuranUniversality.StructuralThree.ClockedResultClosedCore
