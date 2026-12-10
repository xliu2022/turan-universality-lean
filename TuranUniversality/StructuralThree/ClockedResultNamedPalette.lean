module

public import TuranUniversality.StructuralThree.ClockedResultHeavyAtoms
public import TuranUniversality.StructuralThree.ClockedResultCorePalette
public import TuranUniversality.StructuralThree.ClockedFiniteArray
public import TuranUniversality.StructuralThree.ReservoirEmbeddingReflection
public import TuranUniversality.StructuralThree.GraphEmbeddingTransport
public import TuranUniversality.StructuralThree.HeavyEdgePinning

/-!
# The original core-plus-neutral palette is exactly the fixed finite array

Every named vertex is an original terminal vertex.  A sufficiently small
actual template edit fixes every edge on these positive-mass vertices,
and type-preserving reservoir reflection identifies the neutral extension.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable {p : Parameters} {β : BinaryWord}
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  {R : ReductionResult p β (Data := Data)} {A : History p β}
  (C : Selection p β R A) (d : Carrier p β R)
  (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))

noncomputable def namedDeclaredDataEmbedding : Core A ⊕ Unit ↪ Carrier p β R where
  toFun := Sum.elim C.comparison.embedding (fun _ => d)
  inj' := by
    intro v w h
    apply (C.namedDataEmbedding d hd).injective
    have hh := congrArg (toOriginal p β R) h
    cases v <;> cases w <;> exact hh

noncomputable def namedRootEmbedding : p.Roots ⊕ (Core A ⊕ Unit) ↪ p.Roots ⊕ Data where
  toFun := Sum.map id (C.namedDataEmbedding d hd)
  inj' := Function.injective_id.sumMap (C.namedDataEmbedding d hd).injective

noncomputable def namedDeclaredRootEmbedding :
    p.Roots ⊕ (Core A ⊕ Unit) ↪ p.Roots ⊕ Carrier p β R where
  toFun := Sum.map id (C.namedDeclaredDataEmbedding d hd)
  inj' := Function.injective_id.sumMap (C.namedDeclaredDataEmbedding d hd).injective

noncomputable def namedOriginalGraph : RGraph (p.Roots ⊕ (Core A ⊕ Unit)) 3 :=
  R.outerGraph.pullback (C.namedRootEmbedding d hd)

theorem named_original_declared (v : Core A ⊕ Unit) :
    GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph (C.namedDataEmbedding d hd v) =
      {ClockedFiniteArray.kind p A v} := by
  cases v with
  | inl i => exact original_embedding_declared p β R A C.phase C.active C.comparison i
  | inr u =>
    have hh := original_declared p β R d
    rw [hd] at hh
    exact hh

theorem declared_named_graph_eq :
    (graph p β R).pullback (C.namedDeclaredRootEmbedding d hd) = C.namedOriginalGraph d hd := by
  ext e
  simp only [namedOriginalGraph,RGraph.mem_pullback,Finset.map_eq_image,graph_mem_original,
    Finset.image_image]
  have he : Sum.map id (toOriginal p β R) ∘ C.namedDeclaredRootEmbedding d hd =
      C.namedRootEmbedding d hd := by
    funext v
    rcases v with r | (i | u) <;> rfl
  rw [he]

noncomputable def neutralExterior : CoreExteriorEquiv.Exterior C.comparison.embedding :=
  ⟨d,by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact C.core_ne_neutral d hd i (congrArg (toOriginal p β R) hi)⟩

variable (hC : C.HasBounds)

include hC in
theorem physicalPatch_named_eq :
    C.physicalPatch.pullback (C.namedDeclaredRootEmbedding d hd) =
      (ClockedFiniteArray.presentation p A C.phase).graph := by
  let f : Unit → CoreExteriorEquiv.Exterior C.comparison.embedding := fun _ => C.neutralExterior d hd
  have hi : Function.Injective f := fun u v _ => Subsingleton.elim u v
  let b : p.Roots ⊕ (Core A ⊕ Unit) ↪
      p.Roots ⊕ (Core A ⊕ CoreExteriorEquiv.Exterior C.comparison.embedding) :=
    ⟨Sum.map id (Sum.map id f),Function.injective_id.sumMap (Function.injective_id.sumMap hi)⟩
  have hb : b.trans C.templateEquiv.toEmbedding = C.namedDeclaredRootEmbedding d hd := by
    apply Function.Embedding.ext
    intro v
    rcases v with r | (i | u) <;> rfl
  rw [← hb,← RGraph.pullback_comp,C.physicalPatch_pullback_eq hC,RGraph.pullback_eq_inverseImage]
  exact SaturatedReservoirExtension.graph_inverseImage (presentation p A C.phase)
    (fun _ : Unit => neutral (StructuralClockedMachine.terminal p.padding))
    (fun e : CoreExteriorEquiv.Exterior C.comparison.embedding => declaredKind p β R e.val)
    f (fun _ => hd) hi

include hC in
/-- Complete palette equality on actual original roots, core, and neutral point. -/
theorem namedOriginalGraph_eq (η : ℝ) (hη : 0 ≤ η)
    (hroot : ∀ r,η ≤ R.terminal.weights (.inl r))
    (hnamed : ∀ v : Core A ⊕ Unit,η ≤ R.terminal.weights (.inr (C.namedDataEmbedding d hd v)))
    (hedit : ((graph p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
      (originalDeclaredWeight p β R) < η^3) :
    C.namedOriginalGraph d hd = (ClockedFiniteArray.presentation p A C.phase).graph := by
  have he := RGraph.pullback_eq_of_edit_lt (graph p β R) C.physicalPatch
    (C.namedDeclaredRootEmbedding d hd) (originalDeclaredWeight p β R)
    (originalDeclaredWeight_nonneg p β R) η hη (by
      intro v
      cases v with
      | inl r => exact hroot r
      | inr a =>
        cases a with
        | inl i => exact hnamed (.inl i)
        | inr u => exact hnamed (.inr u)) hedit
  rwa [C.declared_named_graph_eq d hd,C.physicalPatch_named_eq d hd hC] at he

end TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection
