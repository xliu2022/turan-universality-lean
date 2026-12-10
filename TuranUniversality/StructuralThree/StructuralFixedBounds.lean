module

public import TuranUniversality.StructuralThree.StructuralFixedParameters
public import TuranUniversality.StructuralThree.ReservoirMacroUpper

@[expose] public section

/-! # The fixed algebraic baseline lies strictly between three quarters and one -/

namespace TuranUniversality.StructuralThree.StructuralFixedParameters

set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem Parameters.roots_pos (p : Parameters) : 0 < Fintype.card p.Roots := by
  rw [StructuralBlockParameters.roots_card p.moduleHalf p.baselineHalf
    p.moduleHalf_pos p.baselineHalf_pos]
  have h := p.baselineHalf_pos
  omega

theorem Parameters.theta_lt_one (p : Parameters) : p.theta < 1 := by
  obtain ⟨w, hw, _⟩ := p.unique_positive_maximizer
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp p.roots_pos
  let z : p.Roots → ℝ := fun r => w (Sum.inl r)
  let y : p.PhysicalKinds → ℝ := fun A => w (Sum.inr A)
  have heq : Sum.elim z y = w := by
    funext a
    cases a <;> rfl
  have hprob : ProbabilityWeights (Sum.elim z y) := by
    rw [heq]
    exact hw.1
  have hbound := ReservoirMacroUpper.phi_bound p.scalar z y hprob r
  have hmax : p.scalar.phi z y = p.scalar.macroMaximum := hw.2.1
  have hpositive : 0 < (z r)^3 := pow_pos (hw.2.2.1 (Sum.inl r)) 3
  rw [hmax] at hbound
  change 6*p.scalar.macroMaximum < 1
  linarith

theorem Parameters.theta_bounds (p : Parameters) : (3:ℝ)/4 < p.theta ∧ p.theta < 1 :=
  ⟨p.theta_gt_three_quarters, p.theta_lt_one⟩

end TuranUniversality.StructuralThree.StructuralFixedParameters
