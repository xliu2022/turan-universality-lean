module

public import TuranUniversality.StructuralThree.ClockedFramePinning

@[expose] public section

/-! # Fixed representatives of all eight actual root blocks -/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open StructuralPhysicalTypes

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

theorem Parameters.moduleHalf_pos (p : Parameters) : 0 < p.moduleHalf := by
  have h := p.thresholds.core_reserve
  have hn : 0 ≤ 512*ConcreteInnerGap.uniformUpper*(Fintype.card p.PhysicalKinds:ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ConcreteInnerGap.uniformUpper_bounds.1.le)
      (Nat.cast_nonneg _)
  have hp : (0:ℝ) < (2*p.moduleHalf:ℕ) := lt_of_le_of_lt hn h
  have : 0 < 2*p.moduleHalf := by exact_mod_cast hp
  omega

theorem Parameters.baselineHalf_pos (p : Parameters) : 0 < p.baselineHalf := by
  have h := p.admissible.curvature_modules
  let m : ℝ := Fintype.card p.PhysicalKinds
  let n : ℝ := p.moduleHalf
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast p.moduleHalf_pos
  have hq : (Fintype.card p.Roots:ℝ) = 2*(p.baselineHalf:ℝ)+14*n := by
    rw [RigidScalarConstruction.roots_card]
    push_cast
    dsimp [n]
    ring
  change 4*(7:ℝ)*(m+1)*(5*(2*p.moduleHalf:ℕ)+m) ≤ (Fintype.card p.Roots:ℝ) at h
  rw [hq] at h
  have h' : 28*(m+1)*(10*n+m) ≤ 2*(p.baselineHalf:ℝ)+14*n := by
    convert h using 1
    push_cast
    dsimp [n]
    ring
  have hlow : 28*(10*n+m) ≤ 28*(m+1)*(10*n+m) := by
    apply mul_le_mul_of_nonneg_right
    · linarith only [hm]
    · linarith only [hn,hm]
  have hp : (0:ℝ) < p.baselineHalf := by linarith only [h', hlow, hn, hm]
  exact_mod_cast hp

theorem Parameters.rootFiber_nonempty (p : Parameters) (b : Block) :
    (p.scalar.rootFiber b).Nonempty := by
  apply Finset.card_pos.mp
  rw [Parameters.scalar, RigidScalarConstruction.rootFiber_card]
  cases b <;> dsimp
  · exact Nat.mul_pos (by decide) p.baselineHalf_pos
  · exact Nat.mul_pos (by decide) p.moduleHalf_pos

noncomputable def Parameters.rootRepresentative (p : Parameters) (b : Block) : p.Roots :=
  (p.rootFiber_nonempty b).choose

theorem Parameters.rootRepresentative_block (p : Parameters) (b : Block) :
    p.scalar.rootBlock (p.rootRepresentative b) = b :=
  (Finset.mem_filter.mp (p.rootFiber_nonempty b).choose_spec).2

end TuranUniversality.StructuralThree.ClockedFixedParameters
