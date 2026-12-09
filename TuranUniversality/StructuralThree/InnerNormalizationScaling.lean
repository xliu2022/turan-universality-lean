module

public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # Scaling invariance of the actual normalized inner graph

Multiplying every weight by a nonzero scalar preserves the normalized
weights and hence the actual inner coefficient. No positive-mass assumption
is required: the formulas also hold when the original support mass is zero.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators

universe u

variable {Data : Type u}

theorem innerMass_scale (U : Finset Data) (x : Data → ℝ) (c : ℝ) :
    innerMass U (fun v => c * x v) = c * innerMass U x := by
  simp only [innerMass, Finset.mul_sum]

variable [DecidableEq Data] {r : ℕ}

theorem innerWeights_scale (U : Finset Data) (x : Data → ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    innerWeights U (fun v => c * x v) = innerWeights U x := by
  funext v
  unfold innerWeights
  rw [innerMass_scale]
  split_ifs with hv
  · exact mul_div_mul_left _ _ hc
  · simp

theorem innerCoefficient_scale (J : RGraph Data r) (U : Finset Data)
    (x : Data → ℝ) (c : ℝ) (hc : c ≠ 0) :
    innerCoefficient J U (fun v => c * x v) = innerCoefficient J U x := by
  unfold innerCoefficient
  rw [innerWeights_scale U x c hc]

theorem innerWeights_div (U : Finset Data) (x : Data → ℝ)
    (c : ℝ) (hc : c ≠ 0) :
    innerWeights U (fun v => x v / c) = innerWeights U x := by
  simpa only [div_eq_mul_inv, mul_comm] using innerWeights_scale U x c⁻¹ (inv_ne_zero hc)

theorem innerCoefficient_div (J : RGraph Data r) (U : Finset Data)
    (x : Data → ℝ) (c : ℝ) (hc : c ≠ 0) :
    innerCoefficient J U (fun v => x v / c) = innerCoefficient J U x := by
  unfold innerCoefficient
  rw [innerWeights_div U x c hc]

end TuranUniversality.StructuralThree
