module

public import TuranUniversality.Weighted.Baseline

@[expose] public section

/-! # An explicit arithmetic gap for removing ambiguous mass

The gap is derived from a reference score, a squared localization error,
and explicit numerical size thresholds. Neither the desired gap nor the
monotonicity of the deletion direction is assumed.
-/

namespace TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic

/-- The root/data comparison term in the ambiguity deletion direction. -/
noncomputable def g (q v : ℝ) : ℝ :=
  (q - 3) / (2 * q) * (1 - v) ^ 2 + (1 - v) * v

/-- A positive reserve in the high-score directional comparison. -/
noncomputable def d (q m : ℝ) : ℝ := (m - 1) * (m - 8) / (16 * q ^ 2)

theorem center_gap (q m : ℝ) (hq : q ≠ 0) :
    3 * (Weighted.coeffA q + m / (8 * q ^ 2)) - g q (m / (2 * q)) =
      (m - 1) * (m - 8) / (8 * q ^ 2) + 3 * m ^ 2 / (8 * q ^ 3) := by
  unfold Weighted.coeffA g
  field_simp [hq]
  ring

theorem g_shift (q v t : ℝ) (hq : q ≠ 0) :
    g q (v + t) = g q v + ((3 - (q + 3) * v) / q) * t -
      (q + 3) / (2 * q) * t ^ 2 := by
  unfold g
  field_simp [hq]
  ring

theorem deviation_le (q m D v : ℝ) (hq : 0 < q)
    (hv : (v - m / (2 * q)) ^ 2 ≤ 2 * m * D / q ^ 3)
    (hqD : 2048 * m * D ≤ q) :
    |v - m / (2 * q)| ≤ 1 / (32 * q) := by
  have hb : 2 * m * D / q ^ 3 ≤ (1 / (32 * q)) ^ 2 := by
    apply (div_le_iff₀ (pow_pos hq 3)).mpr
    have heq : (1 / (32 * q)) ^ 2 * q ^ 3 = q / 1024 := by
      field_simp [ne_of_gt hq]
      ring
    rw [heq]
    linarith
  have h := sq_le_sq.mp (hv.trans hb)
  simpa only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (32 * q))] using h

theorem center_slope_abs_le (q m : ℝ) (hq : 1 ≤ q) (hm : 12 ≤ m) :
    |(3 - (q + 3) * (m / (2 * q))) / q| ≤ 3 * m / q := by
  have hqpos : 0 < q := by linarith
  have hmnonneg : 0 ≤ m := by linarith
  have htermnonneg : 0 ≤ (q + 3) * (m / (2 * q)) := by positivity
  have hcoef : (q + 3) / (2 * q) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hterm : (q + 3) * (m / (2 * q)) ≤ 2 * m := by
    calc
      _ = ((q + 3) / (2 * q)) * m := by ring
      _ ≤ 2 * m := mul_le_mul_of_nonneg_right hcoef hmnonneg
  have habs : |3 - (q + 3) * (m / (2 * q))| ≤
      3 + (q + 3) * (m / (2 * q)) := by
    calc
      _ ≤ |(3 : ℝ)| + |-(q + 3) * (m / (2 * q))| := by
        simpa only [sub_eq_add_neg, neg_mul] using abs_add_le (3 : ℝ) (-((q + 3) * (m / (2 * q))))
      _ = _ := by rw [neg_mul, abs_neg, abs_of_nonneg htermnonneg]; norm_num
  rw [abs_div, abs_of_pos hqpos]
  apply div_le_div_of_nonneg_right _ hqpos.le
  linarith

theorem g_le_center (q m v : ℝ) (hq : 1 ≤ q) (hm : 12 ≤ m)
    (hv : |v - m / (2 * q)| ≤ 1 / (32 * q)) :
    g q v ≤ g q (m / (2 * q)) + 3 * m / (32 * q ^ 2) := by
  have hqpos : 0 < q := by linarith
  have hmnonneg : 0 ≤ m := by linarith
  have hexpand := g_shift q (m / (2 * q)) (v - m / (2 * q)) (ne_of_gt hqpos)
  rw [add_sub_cancel] at hexpand
  have hquad : 0 ≤ (q + 3) / (2 * q) * (v - m / (2 * q)) ^ 2 := by positivity
  have hprod : ((3 - (q + 3) * (m / (2 * q))) / q) * (v - m / (2 * q)) ≤
      3 * m / (32 * q ^ 2) := by
    calc
      _ ≤ |(3 - (q + 3) * (m / (2 * q))) / q| * |v - m / (2 * q)| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ (3 * m / q) * (1 / (32 * q)) :=
        mul_le_mul (center_slope_abs_le q m hq hm) hv (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [ne_of_gt hqpos]
  linarith

theorem above_turning_point (q m v : ℝ) (hq : 0 < q) (hm : 12 ≤ m)
    (hv : |v - m / (2 * q)| ≤ 1 / (32 * q)) :
    3 / (q + 3) < v := by
  have hleft := (abs_le.mp hv).1
  have hcenter : 3 / q < m / (2 * q) - 1 / (32 * q) := by
    calc
      3 / q < (m / 2 - 1 / 32) / q :=
        (div_lt_div_iff_of_pos_right hq).mpr (by linarith)
      _ = _ := by field_simp [ne_of_gt hq]
  have hsmall : 3 / (q + 3) ≤ 3 / q := by
    apply (div_le_div_iff₀ (by linarith) hq).mpr
    linarith
  linarith

theorem d_pos (q m : ℝ) (hq : 0 < q) (hm : 12 ≤ m) : 0 < d q m := by
  unfold d
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem error_budget_le (q C₀ D : ℝ) (hq : 0 < q)
    (hbudget : 32 * (16 * D + 3 * C₀) ≤ q) :
    (16 * D + 3 * C₀) / q ^ 3 ≤ 1 / (32 * q ^ 2) := by
  apply (div_le_iff₀ (pow_pos hq 3)).mpr
  have heq : 1 / (32 * q ^ 2) * q ^ 3 = q / 32 := by
    field_simp [ne_of_gt hq]
  rw [heq]
  linarith

theorem reserve_le (q m : ℝ) (hq : 0 < q) (hm : 12 ≤ m) :
    d q m ≤ (m - 1) * (m - 8) / (8 * q ^ 2) -
      3 * m / (32 * q ^ 2) - 1 / (32 * q ^ 2) := by
  have hnum : 3 * m + 1 ≤ (m - 1) * (m - 8) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ m - 12)]
  have hnumpos : 0 ≤ (m - 1) * (m - 8) :=
    mul_nonneg (by linarith) (by linarith)
  calc
    d q m = (2 * ((m - 1) * (m - 8))) / (32 * q ^ 2) := by
      unfold d
      field_simp [ne_of_gt hq]
      ring
    _ ≤ (4 * ((m - 1) * (m - 8)) - 3 * m - 1) / (32 * q ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp [ne_of_gt hq]; ring

/-- The entire directional reserve follows from score and localization data
at explicit numerical thresholds. -/
theorem high_score_gap (q m C₀ D P v V : ℝ) (hq : 1 ≤ q) (hm : 12 ≤ m)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hP : Weighted.coeffA q + m / (8 * q ^ 2) - C₀ / q ^ 3 ≤ P)
    (hv : (v - m / (2 * q)) ^ 2 ≤ 2 * m * D / q ^ 3)
    (_hV0 : 0 ≤ V) (hV : V ≤ 32 * D / q ^ 3)
    (hqD : 2048 * m * D ≤ q) (hqErr : 32 * (16 * D + 3 * C₀) ≤ q) :
    3 / (q + 3) < v ∧ 0 < d q m ∧ d q m ≤ 3 * P - g q v - V / 2 := by
  have hqpos : 0 < q := by linarith
  have hdev := deviation_le q m D v hqpos hv hqD
  refine ⟨above_turning_point q m v hqpos hm hdev, d_pos q m hqpos hm, ?_⟩
  have hcenter := center_gap q m (ne_of_gt hqpos)
  have hg := g_le_center q m v hq hm hdev
  have herr := error_budget_le q C₀ D hqpos hqErr
  have hreserve := reserve_le q m hqpos hm
  have hpositive : 0 ≤ 3 * m ^ 2 / (8 * q ^ 3) := by positivity
  have hcost : 0 ≤ (16 * D + 3 * C₀) / q ^ 3 := by positivity
  have hVhalf : V / 2 ≤ 16 * (D / q ^ 3) := by
    rw [mul_div_assoc] at hV
    linarith only [hV]
  have herr' : 16 * (D / q ^ 3) + 3 * (C₀ / q ^ 3) ≤ 1 / (32 * q ^ 2) := by
    simpa only [add_div, mul_div_assoc] using herr
  linarith only [hP, hVhalf, hcenter, hg, herr', hreserve, hpositive, hcost]

/-- Beyond the turning point, transferring any nonnegative ambiguous mass
cannot increase the comparison expression, even with the inner correction. -/
theorem g_add_le (q v w u : ℝ) (hq : 0 < q) (hw : 0 ≤ w)
    (hv : 3 / (q + 3) ≤ v) (hu : u ≤ 1 / 6) :
    g q (v + w) + 3 * u * w ^ 2 ≤ g q v := by
  have hvnum : 3 ≤ v * (q + 3) := (div_le_iff₀ (by linarith)).mp hv
  have hlin : ((3 - (q + 3) * v) / q) * w ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hq.le) hw
  have hcoef : 3 * u ≤ (q + 3) / (2 * q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hprod := mul_le_mul_of_nonneg_right hu hq.le
    nlinarith
  have hquad := mul_le_mul_of_nonneg_right hcoef (sq_nonneg w)
  rw [g_shift q v w (ne_of_gt hq)]
  linarith

end TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic
