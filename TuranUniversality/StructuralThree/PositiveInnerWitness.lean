module

public import TuranUniversality.StructuralThree.ConcreteInnerGap

/-!
# A genuine positive finite inner template for every input

The proved positive ordinary density of the actual singleton compiler
forces a finite hom-free template with positive uniform score.  Its score
also obeys the fixed coefficient cap.  No inner extremizer is assumed.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PositiveInnerWitness

open TuranUniversality.Computation Effective ConcreteInnerGap

theorem density_pos (β : BinaryWord) : 0 < turanDensity (decodeGraph (forbiddenCompiler β)) := by
  have hτ : 0 < (tau3 : ℝ) := by exact_mod_cast tau3_bounds.1
  by_cases h : WordHalts β
  · exact hτ.trans ((forbiddenCompiler_density_strict_iff β).mpr h)
  · rw [(forbiddenCompiler_density_eq_iff β).mpr h]
    exact hτ

theorem exists_positive_homFree (β : BinaryWord) :
    ∃ m : ℕ, ∃ J : RGraph (Fin m) 3,
      (decodeGraph (forbiddenCompiler β)).HomFree J ∧
      0 < J.edgePolynomial (fun _ => (m : ℝ)⁻¹) := by
  by_contra h
  push Not at h
  have hbound := turanDensity_upper_of_homFree
    (decodeGraph (forbiddenCompiler β))
    (Finset.card_pos.mpr (forbiddenCompiler_has_edges β)) 0 le_rfl ?_
  · exact (not_le_of_gt (density_pos β)) hbound
  · intro m J hJ
    rw [J.oneEdge_homDensity_polynomial]
    have hh := h m J hJ
    simp only [Fintype.card_fin]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh

/-- An actual finite inner graph with a probability weighting and a
coefficient in the required fixed interval `(0,u]`. -/
theorem exists_bounded_positive_homFree (β : BinaryWord) :
    ∃ m : ℕ, 0 < m ∧ ∃ J : RGraph (Fin m) 3,
      (decodeGraph (forbiddenCompiler β)).HomFree J ∧
      ProbabilityWeights (fun _ : Fin m => (m : ℝ)⁻¹) ∧
      0 < J.edgePolynomial (fun _ => (m : ℝ)⁻¹) ∧
      J.edgePolynomial (fun _ => (m : ℝ)⁻¹) ≤ uniformUpper := by
  obtain ⟨m, J, hJ, hpos⟩ := exists_positive_homFree β
  have hm : 0 < m := by
    by_contra hn
    have hm : m = 0 := by omega
    subst m
    rw [J.edgePolynomial_uniform] at hpos
    norm_num at hpos
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hp : ProbabilityWeights (fun _ : Fin m => (m : ℝ)⁻¹) := by
    simpa only [Fintype.card_fin] using (probabilityWeights_uniform (V := Fin m))
  exact ⟨m, hm, J, hJ, hp, hpos, forbiddenCompiler_weighted_bound β J hJ _ hp⟩

end TuranUniversality.StructuralThree.PositiveInnerWitness
