module

public import TuranUniversality.StructuralThree.CylinderPhysicalTransport
public import TuranUniversality.StructuralThree.CoreReservoirComparison

/-! # Coordinate, type, and module identities under exact cylinder transport -/

@[expose] public section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTransport

open CylinderPhysicalModel CylinderPhysicalTyping

universe u v z
variable {H W H' W' : ℕ}

theorem vertexEquiv_payload (hH : H = H') (hW : W = W') :
    vertexEquiv hH hW payload = payload := by
  subst H'
  subst W'
  rfl

theorem vertexEquiv_symm_payload (hH : H = H') (hW : W = W') :
    (vertexEquiv hH hW).symm payload = payload := by
  subst H'
  subst W'
  rfl

variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seed : State → Bool} [NeZero W] [NeZero W']

omit [Fintype State] [DecidableEq State] in
theorem kind_eq (hH : H = H') (hW : W = W')
    (L : Labeling terminal initial seed H W) (L' : Labeling terminal initial seed H' W')
    (hstate : ∀ c, L.state c = L'.state (cellEquiv hH hW c)) (v : Vertex H W) :
    L.kind v = L'.kind (vertexEquiv hH hW v) := by
  subst H'
  subst W'
  have heq : L = L' := labeling_ext L L' hstate
  subst L'
  rfl

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (T : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
  (hmodules : ∀ e, T.modules e = StructuralPhysicalTypes.modules terminal initial seed e)

theorem relation_defect_eq (hH : H = H') (hW : W = W')
    (L : Labeling terminal initial seed H W) (L' : Labeling terminal initial seed H' W')
    (hstate : ∀ c, L.state c = L'.state (cellEquiv hH hW c))
    (phase : Bool) (x : Vertex H' W' → ℝ) (e : Fin 7) :
    ((L.presentation T hmodules phase ⟨∅, by simp⟩).relation e).defect
        (x ∘ vertexEquiv hH hW) =
      ((L'.presentation T hmodules phase ⟨∅, by simp⟩).relation e).defect x := by
  subst H'
  subst W'
  have heq : L = L' := labeling_ext L L' hstate
  subst L'
  rfl

variable {Data : Type z} [Fintype Data] [DecidableEq Data]

omit [Fintype Roots] [DecidableEq Roots] in
theorem comparison_weights_eq (hH : H = H') (hW : W = W')
    (L : Labeling terminal initial seed H W) (L' : Labeling terminal initial seed H' W')
    (hstate : ∀ c, L.state c = L'.state (cellEquiv hH hW c))
    (kind : Data → StructuralPhysicalTypes.Kind State terminal)
    (f : Vertex H W → Data) (z : Roots → ℝ) (x : Data → ℝ) :
    CoreReservoirComparison.weights kind L'.kind (f ∘ (vertexEquiv hH hW).symm) z x ∘
        coordEquiv Roots (StructuralPhysicalTypes.Kind State terminal) hH hW =
      CoreReservoirComparison.weights kind L.kind f z x := by
  subst H'
  subst W'
  have heq : L = L' := labeling_ext L L' hstate
  subst L'
  funext a
  rcases a with r | v | A <;> rfl

end TuranUniversality.StructuralThree.CylinderPhysicalTransport
