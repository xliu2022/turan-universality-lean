module

public import TuranUniversality.StructuralThree.RootScalar

@[expose] public section

/-! # Explicit arithmetic thresholds for macro curvature

These estimates combine the finite-sum bounds for the actual base polynomial
and actual module correction. They use numerical size conditions only.
-/

namespace TuranUniversality.StructuralThree.CurvatureArithmetic

/-- The base second variation is uniformly negative in the small coordinate
box, after the weighted root and type cross terms have been estimated. -/
theorem base_bound (q m v d Y Z rz rzz ry : ℝ)
    (hq : 0 < q) (hm : 0 ≤ m) (hv : 0 ≤ v) (hvq : v ≤ m / q)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hsize : 64 * m + 16 ≤ q)
    (hrz : -(2 * d * rz) ≤ Y / 8 + 16 * m / q * Z)
    (hrzz : rzz ≤ 2 / q * Z) (hry : 2 * d * ry ≤ 2 * m / q * Y) :
    -v * d ^ 2 - (1 + v) * Z - 2 * d * rz + 2 * rzz -
      (1 - v) * Y + 2 * d * ry ≤ -(3 / 4 : ℝ) * (Y + Z) := by
  have hvY := mul_le_mul_of_nonneg_right hvq hY
  have hvZ : 0 ≤ v * Z := mul_nonneg hv hZ
  have hvd : 0 ≤ v * d ^ 2 := mul_nonneg hv (sq_nonneg d)
  have hmy : 3 * m / q ≤ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ hq).mpr
    linarith
  have hmz : (16 * m + 4) / q ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hq).mpr
    linarith
  have hYcost := mul_le_mul_of_nonneg_right hmy hY
  have hZcost := mul_le_mul_of_nonneg_right hmz hZ
  ring_nf at hrz hrzz hry hvY hYcost hZcost ⊢
  linarith only [hrz, hrzz, hry, hvY, hvZ, hvd, hYcost, hZcost]

/-- A fixed module error of order q⁻¹ uses at most one quarter of the
combined squared direction norm at an explicit threshold. -/
theorem correction_bound (q C L m Y Z E : ℝ)
    (hq : 0 < q) (hC : 0 ≤ C) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hsize : 4 * C * (5 * L + m) ≤ q)
    (hE : E ≤ C / q * (5 * L * Y + m * Z)) :
    E ≤ (Y + Z) / 4 := by
  have hcoeff : C * (5 * L + m) / q ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ hq).mpr
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hcoeff (add_nonneg hY hZ)
  have hcrossY : 0 ≤ C * m * Y / q := by positivity
  have hcrossZ : 0 ≤ C * (5 * L) * Z / q := by positivity
  ring_nf at hE hscaled hcrossY hcrossZ ⊢
  linarith only [hE, hscaled, hcrossY, hcrossZ]

/-- The two proved estimates leave a uniform half-norm curvature margin. -/
theorem combined_bound (Y Z B E : ℝ)
    (hB : B ≤ -(3 / 4 : ℝ) * (Y + Z)) (hE : E ≤ (Y + Z) / 4) :
    B + E ≤ -(1 / 2 : ℝ) * (Y + Z) := by linarith

end TuranUniversality.StructuralThree.CurvatureArithmetic
