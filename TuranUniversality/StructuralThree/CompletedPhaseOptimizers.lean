module

public import TuranUniversality.StructuralThree.CompletedPhaseSymmetry

@[expose] public section

/-! # Both physical phases have corresponding unique positive optimizers

The same inner mass and type totals occur in both phases. All core
coordinates are strictly positive, and the literal root/port swap is
proved to exchange the two unique maximizing vectors.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling

open Weighted CompletedProfile CylinderPhysicalModel RigidPhaseSymmetry
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)
  {n N : ℕ}
  (C : RigidScalarConstruction.IndexedCodes terminal n N)
  (hC : RigidScalarConstruction.Inside terminal C)

abbrev phasePresentation (phase : Bool) (inner : RGraph (Vertex H W) 3) :=
  L.presentation (RigidScalarConstruction.scalar terminal initial seedFlag C hC)
    (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) phase inner

theorem exists_symmetric_completed_optimizers
    (ε u : ℝ) (length : ℕ)
    (h : StructuralBlockParameters.Conditions terminal
      (RigidScalarConstruction.scalar terminal initial seedFlag C hC) ε u length)
    (hu : 0 < u) (huε : u ≤ 1/6-ε) (hWH : W ≤ H)
    (inner : RGraph (Vertex H W) 3) (κ : ℝ) (hκ : 0 < κ) (hκu : κ ≤ u) :
    ∃ p : Bool → PhaseCoord State terminal n N H W → ℝ,
      (∀ b, ProbabilityWeights (p b) ∧
        (∀ q, ProbabilityWeights q →
          score (L.phasePresentation C hC b inner) payload κ q ≤
            score (L.phasePresentation C hC b inner) payload κ (p b)) ∧
        (RigidScalarConstruction.scalar terminal initial seedFlag C hC).macroMaximum <
          score (L.phasePresentation C hC b inner) payload κ (p b) ∧
        (∀ i, 0 < core (p b) i) ∧
        (RigidScalarConstruction.scalar terminal initial seedFlag C hC).BlockConstant (root (p b))) ∧
      (∀ b, p (!b) = p b ∘ coordinateSwap) ∧
      (∀ b, aggregate L.kind (p (!b)) = aggregate L.kind (p b)) ∧
      (∀ b, core (p (!b)) payload = core (p b) payload) ∧
      score (L.phasePresentation C hC false inner) payload κ (p false) =
        score (L.phasePresentation C hC true inner) payload κ (p true) := by
  let S := RigidScalarConstruction.scalar terminal initial seedFlag C hC
  let : Nonempty (RigidScalarConstruction.Roots n N ⊕ StructuralPhysicalTypes.Kind State terminal) :=
    ⟨Sum.inr (StructuralPhysicalTypes.payload terminal)⟩
  have hex (b : Bool) : ∃! p : PhaseCoord State terminal n N H W → ℝ,
      ProbabilityWeights p ∧ ∀ q, ProbabilityWeights q →
        score (L.phasePresentation C hC b inner) payload κ q ≤
          score (L.phasePresentation C hC b inner) payload κ p := by
    exact exists_unique_structural_maximizer terminal S ε u length h hu huε
      (L.phasePresentation C hC b inner) payload profile
      (fun v => (by norm_num : (1/6:ℝ) ≤ 1).trans (profile_ge_one v)) profile_payload
      (L.presentation_profile_zero S (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) b inner)
      (L.presentation_oscillation S (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC)
        b inner hWH) κ hκ hκu
  choose p hp huniq using hex
  have hblocks (b : Bool) : S.BlockConstant (root (p b)) :=
    blockConstant_of_maximizer (L.phasePresentation C hC b inner) payload κ (p b)
      (hp b).1 h.blocks (hp b).2
  have hgain (b : Bool) : S.macroMaximum < score (L.phasePresentation C hC b inner) payload κ (p b) := by
    obtain ⟨w, ⟨hw, hwmax, hwpos, _⟩, _⟩ := h.unique_positive_maximizer terminal S ε u length
    obtain ⟨v, hv, hvgain⟩ := exists_score_gt_macro (L.phasePresentation C hC b inner) payload profile
      (fun i => (by norm_num : (0:ℝ) ≤ 1).trans (profile_ge_one i)) profile_payload
      (L.presentation_profile_zero S (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) b inner)
      w hw (fun A => hwpos (Sum.inr A)) κ hκ
    rw [hwmax] at hvgain
    exact hvgain.trans_le ((hp b).2 v hv)
  have hpos (b : Bool) : ∀ i, 0 < core (p b) i :=
    core_positive_of_structural_gain terminal S ε u length h hu huε
      (L.phasePresentation C hC b inner) payload profile
      (fun i => (by norm_num : (0:ℝ) < 1).trans_le (profile_ge_one i))
      (L.presentation_oscillation S (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC)
        b inner hWH) (p b) (hp b).1 κ hκu (hgain b)
  have hle (b : Bool) : score (L.phasePresentation C hC b inner) payload κ (p b) ≤
      score (L.phasePresentation C hC (!b) inner) payload κ (p (!b)) := by
    have hh := (hp (!b)).2 (p b ∘ coordinateSwap) (coordinateSwap_probability (p b) (hp b).1)
    rwa [L.completed_score_phase_swap C hC b inner κ (p b) (hp b).1 (hblocks b)] at hh
  have heq (b : Bool) : score (L.phasePresentation C hC b inner) payload κ (p b) =
      score (L.phasePresentation C hC (!b) inner) payload κ (p (!b)) := by
    exact le_antisymm (hle b) (by simpa using hle (!b))
  have hswap (b : Bool) : p (!b) = p b ∘ coordinateSwap := by
    apply (huniq (!b) _ ?_).symm
    refine ⟨coordinateSwap_probability (p b) (hp b).1, ?_⟩
    intro q hq
    rw [L.completed_score_phase_swap C hC b inner κ (p b) (hp b).1 (hblocks b), heq b]
    exact (hp (!b)).2 q hq
  refine ⟨p, (fun b => ⟨(hp b).1, (hp b).2, hgain b, hpos b, hblocks b⟩), hswap, ?_, ?_, ?_⟩
  · intro b
    rw [hswap b, L.aggregate_coordinateSwap]
  · intro b
    rw [hswap b, core_coordinateSwap]
    simp only [Function.comp_apply, vertexSwap_payload]
  · simpa using heq false

end CylinderPhysicalTyping.Labeling

end TuranUniversality.StructuralThree
