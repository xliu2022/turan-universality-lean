module

public import TuranUniversality.StructuralThree.CompletedPhaseOptimizers

@[expose] public section

/-! # The positive, phase-independent value of the selected ordinary test -/

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling

open Weighted CompletedProfile CylinderPhysicalModel RigidPhaseSymmetry
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]

noncomputable def phaseAmplitude (phase : Bool)
    (p : Coord Roots (Vertex H W) (StructuralPhysicalTypes.Kind State terminal) → ℝ) : ℝ :=
  (∏ r, root p r) * core p payload * core p (phasePort (if phase then 1 else 0)) *
    aggregate L.kind p (StructuralPhysicalTypes.neutral terminal)

omit [DecidableEq Roots] in
theorem phaseAmplitude_pos (phase : Bool)
    (p : Coord Roots (Vertex H W) (StructuralPhysicalTypes.Kind State terminal) → ℝ)
    (hz : ∀ r, 0 < root p r) (hx : ∀ i, 0 < core p i)
    (hy : 0 < aggregate L.kind p (StructuralPhysicalTypes.neutral terminal)) :
    0 < L.phaseAmplitude phase p :=
  mul_pos (mul_pos (mul_pos (Finset.prod_pos (fun r _ => hz r)) (hx payload))
    (hx (phasePort _))) hy

theorem phaseAmplitude_pos_of_gain
    (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
    (hm : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
    (ε u : ℝ) (length : ℕ)
    (h : StructuralBlockParameters.Conditions terminal S ε u length)
    (hu : 0 < u) (huε : u ≤ 1/6-ε) (hWH : W ≤ H)
    (phase : Bool) (inner : RGraph (Vertex H W) 3) (κ : ℝ) (hκu : κ ≤ u)
    (p : Coord Roots (Vertex H W) (StructuralPhysicalTypes.Kind State terminal) → ℝ)
    (hp : ProbabilityWeights p)
    (hgain : S.macroMaximum < score (L.presentation S hm phase inner) payload κ p) :
    0 < L.phaseAmplitude phase p := by
  let : Nonempty (Roots ⊕ StructuralPhysicalTypes.Kind State terminal) :=
    ⟨Sum.inr (StructuralPhysicalTypes.payload terminal)⟩
  have hq : (0:ℝ) < Fintype.card Roots := by
    exact_mod_cast h.score.ambiguity.roots_pos
  have hs := strict_margins_of_gain (L.presentation S hm phase inner) payload p hp κ u ε length
    h.score.ambiguity hu.le hκu huε h.score.root_size h.score.type_size hgain
  apply L.phaseAmplitude_pos phase p
  · intro r
    exact (div_pos (by norm_num : (0:ℝ)<15) (mul_pos (by norm_num) hq)).trans (hs.1 r).1
  · exact core_positive_of_structural_gain terminal S ε u length h hu huε
      (L.presentation S hm phase inner) payload profile
      (fun i => (by norm_num : (0:ℝ)<1).trans_le (profile_ge_one i))
      (L.presentation_oscillation S hm phase inner hWH) p hp κ hκu hgain
  · exact (div_pos (by norm_num : (0:ℝ)<7) (mul_pos (by norm_num) hq)).trans
      (hs.2 (StructuralPhysicalTypes.neutral terminal)).1

variable {n N : ℕ}

/-- The root product is invariant under its actual permutation, and the
selected port is exchanged with the opposite phase's selected port. -/
theorem phaseAmplitude_swap (phase : Bool)
    (p : PhaseCoord State terminal n N H W → ℝ) :
    L.phaseAmplitude (!phase) (p ∘ coordinateSwap) = L.phaseAmplitude phase p := by
  unfold phaseAmplitude
  rw [root_coordinateSwap, core_coordinateSwap, L.aggregate_coordinateSwap]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp (rootSwap n N)]
  simp only [vertexSwap_payload, vertexSwap_phasePort]
  cases phase <;> rfl

end TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling
