module

public import TuranUniversality.StructuralThree.ClockedResultNamedPalette
public import TuranUniversality.StructuralThree.RolePatternPullback

/-!
# Literal roles of every declared vertex of a terminal result

The actual canonical injection determines the core roles.  Each remaining
vertex keeps its actual singleton kind.  The proved physical patch is
exactly the completed finite role graph under this assignment.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  CompletedProfile StructuralPhysicalTypes ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u
variable {p : Parameters} {β : BinaryWord}
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  {R : ReductionResult p β (Data := Data)} {A : History p β}
  (C : Selection p β R A)

def declaredDataRole (b : Carrier p β R) : Core A ⊕ p.PhysicalKinds :=
  Sum.elim Sum.inl (fun d => Sum.inr (declaredKind p β R d.val))
    ((CoreExteriorEquiv.equiv C.comparison.embedding).symm b)

def declaredRole : p.Roots ⊕ Carrier p β R → ProfileCoord A :=
  Sum.map id C.declaredDataRole

@[simp] theorem declaredRole_root (r : p.Roots) : C.declaredRole (.inl r) = .inl r := rfl
@[simp] theorem declaredRole_data (b : Carrier p β R) :
    C.declaredRole (.inr b) = .inr (C.declaredDataRole b) := rfl

@[simp] theorem declaredDataRole_core (i : Core A) :
    C.declaredDataRole (C.comparison.embedding i) = .inl i := by
  have he : (CoreExteriorEquiv.equiv C.comparison.embedding).symm (C.comparison.embedding i) =
      Sum.inl i := (CoreExteriorEquiv.equiv C.comparison.embedding).symm_apply_eq.mpr rfl
  rw [declaredDataRole,he]
  rfl

theorem declaredDataRole_exterior (b : Carrier p β R)
    (hb : b ∉ Finset.univ.image C.comparison.embedding) :
    C.declaredDataRole b = .inr (declaredKind p β R b) := by
  have he : (CoreExteriorEquiv.equiv C.comparison.embedding).symm b =
      Sum.inr (⟨b,hb⟩ : CoreExteriorEquiv.Exterior C.comparison.embedding) :=
    (CoreExteriorEquiv.equiv C.comparison.embedding).symm_apply_eq.mpr rfl
  rw [declaredDataRole,he]
  rfl

theorem declaredRole_comp_templateEquiv :
    C.declaredRole ∘ C.templateEquiv =
      Sum.map id (Sum.map id (fun d : CoreExteriorEquiv.Exterior C.comparison.embedding =>
        declaredKind p β R d.val)) := by
  funext v
  rcases v with r | (i | d)
  · rfl
  · exact congrArg Sum.inr (C.declaredDataRole_core i)
  · exact congrArg Sum.inr (C.declaredDataRole_exterior d.val d.property)

theorem declaredRole_named (d : Carrier p β R)
    (hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding))
    (v : Core A ⊕ Unit) :
    C.declaredRole (C.namedDeclaredRootEmbedding d hd (.inr v)) =
      Sum.inr (Sum.map id (fun _ : Unit => neutral (StructuralClockedMachine.terminal p.padding)) v) := by
  cases v with
  | inl i => exact congrArg Sum.inr (C.declaredDataRole_core i)
  | inr u =>
    change Sum.inr (C.declaredDataRole d) = _
    rw [C.declaredDataRole_exterior d (C.neutralExterior d hd).property,hd]
    rfl

theorem physicalPatch_eq_roleGraph (hC : C.HasBounds) :
    C.physicalPatch = (CompletedRolePattern.pattern (presentation p A C.phase)).graph C.declaredRole := by
  have hh : C.physicalPatch.pullback C.templateEquiv.toEmbedding =
      ((CompletedRolePattern.pattern (presentation p A C.phase)).graph C.declaredRole).pullback
        C.templateEquiv.toEmbedding := by
    rw [C.physicalPatch_pullback_eq hC,FiniteRolePattern.graph_pullback]
    change C.physicalTemplate.graph =
      (CompletedRolePattern.pattern (presentation p A C.phase)).graph (C.declaredRole ∘ C.templateEquiv)
    rw [C.declaredRole_comp_templateEquiv]
    exact SaturatedReservoirExtension.graph_eq_rolePattern (presentation p A C.phase)
      (fun d : CoreExteriorEquiv.Exterior C.comparison.embedding => declaredKind p β R d.val)
  apply RGraph.eq_of_all_edgePolynomial_eq
  intro y
  rw [← C.physicalPatch.pullback_equiv_polynomial C.templateEquiv y,hh,
    RGraph.pullback_equiv_polynomial]

end TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection
