module

public import TuranUniversality.StructuralThree.CylinderPhysicalModuleDefect
public import TuranUniversality.StructuralThree.CompletedProfile

/-!
# Exact transport of a completed cylinder along its proved dimensions

The maps below transport all physical vertices and completed-profile
coordinates, including the roots and the reservoirs.  Equality of the
actual cell states then gives equality of the completed score.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTransport

open CylinderPhysicalModel CylinderPhysicalTyping

universe u v
variable {H W H' W' : ℕ}

def cellEquiv (hH : H = H') (hW : W = W') : Cell H W ≃ Cell H' W' := by
  subst H'
  subst W'
  exact Equiv.refl _

theorem cellEquiv_apply (hH : H = H') (hW : W = W') (c : Cell H W) :
    cellEquiv hH hW c = (Fin.cast (congrArg (fun n => n + 1) hH) c.1, Fin.cast hW c.2) := by
  subst H'
  subst W'
  rfl

def vertexEquiv (hH : H = H') (hW : W = W') : Vertex H W ≃ Vertex H' W' := by
  subst H'
  subst W'
  exact Equiv.refl _

def coordEquiv (Roots Kinds : Type*) (hH : H = H') (hW : W = W') :
    CompletedProfile.Coord Roots (Vertex H W) Kinds ≃
      CompletedProfile.Coord Roots (Vertex H' W') Kinds :=
  Equiv.sumCongr (Equiv.refl Roots) (Equiv.sumCongr (vertexEquiv hH hW) (Equiv.refl Kinds))

variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seed : State → Bool} [NeZero W] [NeZero W']

omit [Fintype State] [DecidableEq State] in
theorem labeling_ext (L L' : Labeling terminal initial seed H W)
    (h : ∀ c, L.state c = L'.state c) : L = L' := by
  cases L
  cases L'
  simp only [Labeling.mk.injEq]
  exact funext h

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (T : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
  (hmodules : ∀ e, T.modules e = StructuralPhysicalTypes.modules terminal initial seed e)

theorem score_eq (hH : H = H') (hW : W = W')
    (L : Labeling terminal initial seed H W) (L' : Labeling terminal initial seed H' W')
    (hstate : ∀ c, L.state c = L'.state (cellEquiv hH hW c))
    (phase : Bool) (κ : ℝ)
    (q : CompletedProfile.Coord Roots (Vertex H' W') (StructuralPhysicalTypes.Kind State terminal) → ℝ) :
    CompletedProfile.score (L.presentation T hmodules phase ⟨∅, by simp⟩) payload κ
      (q ∘ coordEquiv Roots (StructuralPhysicalTypes.Kind State terminal) hH hW) =
    CompletedProfile.score (L'.presentation T hmodules phase ⟨∅, by simp⟩) payload κ q := by
  subst H'
  subst W'
  have heq : L = L' := labeling_ext L L' hstate
  subst L'
  rfl

omit [Fintype State] [DecidableEq State] [NeZero W] [NeZero W'] [Fintype Roots] [DecidableEq Roots] in
theorem probability_iff {Kinds : Type*} [Fintype Kinds] [Fintype Roots]
    (hH : H = H') (hW : W = W')
    (q : CompletedProfile.Coord Roots (Vertex H' W') Kinds → ℝ) :
    ProbabilityWeights (q ∘ coordEquiv Roots Kinds hH hW) ↔ ProbabilityWeights q := by
  subst H'
  subst W'
  have heq : (q ∘ coordEquiv Roots Kinds (H := H) (W := W) rfl rfl) = q := by
    funext v
    rcases v with r | v | k <;> rfl
  rw [heq]

end TuranUniversality.StructuralThree.CylinderPhysicalTransport
