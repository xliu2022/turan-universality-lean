module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # An executable denominator for value and coordinate precision

The denominator is computed entirely in the rationals. Its real estimates
simultaneously provide the cubic root-size budget and the squared dyadic
accuracy needed for a score-gap-to-distance estimate. The same denominator
also controls the three-uniform normalization factor six.
-/

namespace TuranUniversality.StructuralThree.PrecisionBudget

/-- A positive, executable denominator depending only on rational and natural data. -/
def denominator (C : ℚ) (q k : ℕ) : ℕ :=
  1 + ⌈C * ((q : ℚ) ^ 3 + 8 * (4 : ℚ) ^ k)⌉₊

theorem denominator_pos (C : ℚ) (q k : ℕ) : 0 < denominator C q k := by
  simp only [denominator]
  omega

theorem denominator_cast_pos (C : ℚ) (q k : ℕ) : (0 : ℝ) < denominator C q k := by
  exact_mod_cast denominator_pos C q k

theorem budget_le_denominator (C : ℚ) (q k : ℕ) :
    (C : ℝ) * ((q : ℝ) ^ 3 + 8 * (4 : ℝ) ^ k) ≤ denominator C q k := by
  have h := Nat.le_ceil (C * ((q : ℚ) ^ 3 + 8 * (4 : ℚ) ^ k))
  have hcast : (C : ℝ) * ((q : ℝ) ^ 3 + 8 * (4 : ℝ) ^ k) ≤
      (⌈C * ((q : ℚ) ^ 3 + 8 * (4 : ℚ) ^ k)⌉₊ : ℝ) := by
    exact_mod_cast h
  simp only [denominator, Nat.cast_add, Nat.cast_one]
  linarith

theorem root_budget_le_denominator (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    (C : ℝ) * (q : ℝ) ^ 3 ≤ denominator C q k := by
  have hCreal : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hfull := budget_le_denominator C q k
  have hextra : 0 ≤ (C : ℝ) * (8 * (4 : ℝ) ^ k) := by positivity
  nlinarith

theorem accuracy_budget_le_denominator (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    8 * (C : ℝ) * (4 : ℝ) ^ k ≤ denominator C q k := by
  have hCreal : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hfull := budget_le_denominator C q k
  have hextra : 0 ≤ (C : ℝ) * (q : ℝ) ^ 3 := by positivity
  nlinarith

theorem ratio_le_root_cube (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) (hq : 0 < q) :
    (C : ℝ) / denominator C q k ≤ 1 / (q : ℝ) ^ 3 := by
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_div_iff₀ (denominator_cast_pos C q k) (by positivity)).mpr
  simpa only [one_mul] using root_budget_le_denominator C q k hC

theorem ratio_nonneg (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    0 ≤ (C : ℝ) / denominator C q k := by
  have hCreal : (0 : ℝ) ≤ C := by exact_mod_cast hC
  exact div_nonneg hCreal (denominator_cast_pos C q k).le

theorem dyadic_square (k : ℕ) :
    (1 / (2 : ℝ) ^ k) ^ 2 = 1 / (4 : ℝ) ^ k := by
  have hp : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [div_pow, one_pow, pow_two, hp]

theorem eight_ratio_le_dyadic_square (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    8 * ((C : ℝ) / denominator C q k) ≤ (1 / (2 : ℝ) ^ k) ^ 2 := by
  rw [dyadic_square]
  have h : (8 * (C : ℝ)) / denominator C q k ≤ 1 / (4 : ℝ) ^ k := by
    apply (div_le_div_iff₀ (denominator_cast_pos C q k) (by positivity)).mpr
    simpa only [one_mul] using accuracy_budget_le_denominator C q k hC
  simpa only [mul_div_assoc] using h

theorem dyadic_square_le (k : ℕ) : (1 / (2 : ℝ) ^ k) ^ 2 ≤ 1 / (2 : ℝ) ^ k := by
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
  have hone : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
    exact (div_le_one (by positivity)).mpr hp
  nlinarith

theorem coordinate_error_le (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) (t : ℝ)
    (ht : t ^ 2 ≤ 8 * ((C : ℝ) / denominator C q k)) :
    |t| ≤ 1 / (2 : ℝ) ^ k := by
  have h := sq_le_sq.mp (ht.trans (eight_ratio_le_dyadic_square C q k hC))
  simpa only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)] using h

theorem ratio_le_dyadic (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    (C : ℝ) / denominator C q k ≤ 1 / (2 : ℝ) ^ k := by
  have h := (eight_ratio_le_dyadic_square C q k hC).trans (dyadic_square_le k)
  have hn := ratio_nonneg C q k hC
  linarith

theorem six_ratio_le_dyadic (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) :
    6 * ((C : ℝ) / denominator C q k) ≤ 1 / (2 : ℝ) ^ k := by
  have h := (eight_ratio_le_dyadic_square C q k hC).trans (dyadic_square_le k)
  have hn := ratio_nonneg C q k hC
  linarith

theorem value_error_le (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) (t : ℝ)
    (ht : |t| ≤ (C : ℝ) / denominator C q k) : |t| ≤ 1 / (2 : ℝ) ^ k :=
  ht.trans (ratio_le_dyadic C q k hC)

theorem normalized_value_error_le (C : ℚ) (q k : ℕ) (hC : 0 ≤ C) (t : ℝ)
    (ht : |t| ≤ (C : ℝ) / denominator C q k) : |6 * t| ≤ 1 / (2 : ℝ) ^ k := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans (six_ratio_le_dyadic C q k hC)

end TuranUniversality.StructuralThree.PrecisionBudget
