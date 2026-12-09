module

public import TuranUniversality.StructuralSuspension.DensityScaling
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! # Numerical and algebraic transfer of suspension densities

The proved ordinary density formula has a positive rational multiplier.
With at least one new root, this multiplier is strictly below one. An
algebraic input density therefore gives an algebraic output density; the
input algebraicity is an explicit hypothesis throughout that transfer.
-/

namespace TuranUniversality.StructuralSuspension

/-- The exact scalar multiplying the inner ordinary Turán density. -/
noncomputable def densityFactor (s : ℕ) : ℝ :=
  27 * ((s + 3).factorial : ℝ) / (6 * (s + 3 : ℝ) ^ (s + 3))

theorem densityFactor_pos (s : ℕ) : 0 < densityFactor s := by
  have hfac := Nat.factorial_pos (s + 3)
  unfold densityFactor
  positivity

@[simp] theorem densityFactor_zero : densityFactor 0 = 1 := by
  norm_num [densityFactor]

/-- Bound each of the last `s` factors by the largest factor. -/
theorem suspension_factorial_le (s : ℕ) : (s + 3).factorial ≤ 6 * (s + 3) ^ s := by
  have hfac := Nat.factorial_mul_ascFactorial 3 s
  norm_num at hfac
  calc
    (s + 3).factorial = 6 * Nat.ascFactorial 4 s := by
      simpa only [Nat.add_comm] using hfac.symm
    _ ≤ 6 * (3 + s) ^ s := Nat.mul_le_mul_left 6 (Nat.ascFactorial_le_pow_add 3 s)
    _ = 6 * (s + 3) ^ s := by rw [Nat.add_comm 3 s]

/-- A uniform cubic upper bound for the exact density multiplier. -/
theorem densityFactor_le (s : ℕ) : densityFactor s ≤ 27 / (s + 3 : ℝ) ^ 3 := by
  have hr : 0 < (s + 3 : ℝ) := by positivity
  have hfac : ((s + 3).factorial : ℝ) ≤ 6 * (s + 3 : ℝ) ^ s := by
    exact_mod_cast suspension_factorial_le s
  unfold densityFactor
  calc
    27 * ((s + 3).factorial : ℝ) / (6 * (s + 3 : ℝ) ^ (s + 3)) ≤
        27 * (6 * (s + 3 : ℝ) ^ s) / (6 * (s + 3 : ℝ) ^ (s + 3)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num)) (by positivity)
    _ = 27 / (s + 3 : ℝ) ^ 3 := by
      rw [pow_add]
      field_simp

theorem densityFactor_lt_one (s : ℕ) (hs : 1 ≤ s) : densityFactor s < 1 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr : (3 : ℝ) < s + 3 := by linarith
  apply (densityFactor_le s).trans_lt
  apply (div_lt_one (by positivity)).mpr
  simpa only [show (3 : ℝ) ^ 3 = 27 by norm_num] using
    pow_lt_pow_left₀ hr (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)

theorem densityFactor_le_one (s : ℕ) : densityFactor s ≤ 1 := by
  by_cases hs : s = 0
  · subst s
    exact densityFactor_zero.le
  · exact (densityFactor_lt_one s (by omega)).le

theorem outputFamily_density_factor (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ) :
    familyTuranDensity (outputFamily F s) = densityFactor s * familyTuranDensity F :=
  outputFamily_density_formula F hedges s

theorem outputFamily_density_pos (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ)
    (hF : 0 < familyTuranDensity F) : 0 < familyTuranDensity (outputFamily F s) := by
  rw [outputFamily_density_factor F hedges s]
  exact mul_pos (densityFactor_pos s) hF

theorem outputFamily_density_lt_one (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ) (hs : 1 ≤ s) :
    familyTuranDensity (outputFamily F s) < 1 := by
  rw [outputFamily_density_factor F hedges s]
  calc
    densityFactor s * familyTuranDensity F ≤ densityFactor s * 1 :=
      mul_le_mul_of_nonneg_left (familyTuranDensity_le_one F) (densityFactor_pos s).le
    _ = densityFactor s := mul_one _
    _ < 1 := densityFactor_lt_one s hs

theorem outputFamily_density_mem_Ioo (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ) (hs : 1 ≤ s)
    (hF : 0 < familyTuranDensity F) :
    familyTuranDensity (outputFamily F s) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨outputFamily_density_pos F hedges s hF, outputFamily_density_lt_one F hedges s hs⟩

/-- With no added roots, the output has the original ordinary density. -/
theorem outputFamily_density_zero_roots (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) :
    familyTuranDensity (outputFamily F 0) = familyTuranDensity F := by
  rw [outputFamily_density_factor F hedges 0, densityFactor_zero, one_mul]

/-- The multiplier is the image of an explicitly specified rational number. -/
theorem densityFactor_eq_ratCast (s : ℕ) :
    densityFactor s =
      ((27 * ((s + 3).factorial : ℚ) / (6 * (s + 3 : ℚ) ^ (s + 3)) : ℚ) : ℝ) := by
  simp [densityFactor]

theorem densityFactor_isAlgebraic (s : ℕ) : IsAlgebraic ℚ (densityFactor s) := by
  rw [densityFactor_eq_ratCast]
  exact isAlgebraic_ratCast ℚ _

/-- Algebraicity is transferred from the stated input density assumption. -/
theorem outputFamily_density_isAlgebraic (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ)
    (hF : IsAlgebraic ℚ (familyTuranDensity F)) :
    IsAlgebraic ℚ (familyTuranDensity (outputFamily F s)) := by
  rw [outputFamily_density_factor F hedges s]
  exact (densityFactor_isAlgebraic s).mul hF

end TuranUniversality.StructuralSuspension
