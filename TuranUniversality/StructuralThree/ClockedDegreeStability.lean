module

public import TuranUniversality.StructuralThree.ClockedVertexExtension
public import TuranUniversality.StructuralThree.RootedCanonicalStructure
public import TuranUniversality.StructuralThree.ClockedExactDensity
public import TuranUniversality.Stability.NearExtremal

@[expose] public section

/-! # Ordinary degree stability at the actual clocked Turán density

The true one-vertex extension and exact canonical symmetrization discharge
the two structural inputs of the proved finite Psi theorem. Literal
WordHalts supplies the accepting core, the common sharp value and its
global polynomial bound. No ordinary stability premise remains.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedDegreeStability

open Stability TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedCanonicalClass ClockedVertexExtension

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u

theorem free_homClosed (p : Parameters) (β : BinaryWord) : HomClosed (freeClass.{u} p β) := by
  intro V W _ _ _ _ G H f hf hH
  exact RootedCanonicalFamily.free_of_hom (p.rootedFamily β) _ G H hf hH

theorem canonical_embeddingClosed (p : Parameters) (β : BinaryWord) :
    EmbeddingClosed (canonicalClass.{u} p β) := by
  intro V W _ _ _ _ G H f hf hH
  exact hH.of_hom hf.2

theorem symmetrized_stable (p : Parameters) (β : BinaryWord) (F : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      SymmetrizedStable (freeClass.{u} p β) (canonicalClass p β) F ε N := by
  refine ⟨1,by norm_num,0,?_⟩
  intro V _ _ G hG _ _ hsym
  exact RootedCanonicalStructure.canonical_of_symmetrized_free (p.rootedFamily β) _
    le_rfl G hG hsym

theorem degree_stable (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hF : p.scalar.macroMaximum < F) (hbound : DecoratedUpperBound.{u} p β F)
    (hglobal : PolynomialBound (freeClass.{u} p β) F) :
    DegreeStable (freeClass.{u} p β) (canonicalClass p β) F := by
  have hpos : 0 < F := by
    have h := p.theta_gt_three_quarters
    unfold Parameters.theta at h
    linarith
  exact degreeStable_of_symmetrized_vertexExtendable (freeClass p β) (canonicalClass p β)
    (by decide) (free_homClosed p β) (canonical_embeddingClosed p β) hpos hglobal
    (symmetrized_stable p β F) (vertex_extendable p β F hF hbound)

/-- Genuine degree stability for the actual old ordinary catalogue,
with its actual Turán density as the degree threshold. -/
theorem degree_stable_of_halts (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    DegreeStable (freeClass.{u} p β) (canonicalClass p β)
      (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) := by
  obtain ⟨v,F,hv,hF,hd,_,_,_,_,hglobal⟩ :=
    ClockedExactDensity.halting_optimizers_exact_density.{u} p β hβ
  have hbound : DecoratedUpperBound.{u} p β F :=
    decorated_bound_of_completed p β (canonicalHistory p β hβ) F hF.le
      (fun b q hq => (hv b).2.2.1 q hq)
  have hs := degree_stable p β F hF hbound
    (fun {_} _ _ G hG x hx => hglobal _ G hG x hx)
  simpa only [hd,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] using hs

end TuranUniversality.StructuralThree.ClockedDegreeStability
