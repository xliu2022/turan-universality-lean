module

public import TuranUniversality.StructuralThree.CorrectionBounds

@[expose] public section

/-! # Completing the square in the fine localization estimate

This is the real-arithmetic step between the refined score bound and its
localization consequences. The small total data mass supplies uniform
variance coefficients, and two explicit conditions absorb the cubic and
quartic correction errors. All hypotheses are numerical inequalities;
no optimization or localization conclusion is an input.
-/

namespace TuranUniversality.StructuralThree.LocalizationArithmetic

/-- Small total data mass leaves a definite root-variance coefficient. -/
theorem root_variance_coefficient (s w t : ℝ)
    (hs : s + t = 1) (hwt : w ≤ t) (ht : t ≤ 1 / 48) :
    1 / 16 ≤ s / 12 - w / 2 := by
  linarith

/-- The type-variance penalty also retains a definite coefficient. -/
theorem type_variance_coefficient (s t : ℝ)
    (hs : s + t = 1) (ht : t ≤ 1 / 48) : 1 / 4 ≤ s / 2 := by
  linarith

/-- The loss from replacing the root mass by one uses one quarter of the
available cubic penalty. -/
theorem type_mass_cubic_absorption (m ε v t : ℝ) (hm : 0 < m)
    (hv : 0 ≤ v) (hvt : v ≤ t) (hεm : 2 ≤ ε * m) :
    t * v ^ 2 / (2 * m) ≤ ε * t ^ 3 / 4 := by
  have ht : 0 ≤ t := hv.trans hvt
  have hv2 : v ^ 2 ≤ t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvt) (add_nonneg ht hv)]
  have htv := mul_le_mul_of_nonneg_left hv2 ht
  have hscaled := mul_le_mul_of_nonneg_right hεm (pow_nonneg ht 3)
  apply (div_le_iff₀ (show 0 < 2 * m by positivity)).mpr
  nlinarith only [htv, hscaled]

/-- The explicit smallness condition on the correction constant absorbs
the quartic error into a second quarter of the cubic penalty. -/
theorem correction_quartic_absorption (C ε v t : ℝ)
    (hv : 0 ≤ v) (hvt : v ≤ t) (hsmall : 64 * C ^ 2 * t ≤ ε) :
    16 * C ^ 2 * v ^ 4 ≤ ε * t ^ 3 / 4 := by
  have ht : 0 ≤ t := hv.trans hvt
  have hv4 : v ^ 4 ≤ t ^ 4 := by gcongr
  have hquart := mul_le_mul_of_nonneg_left hv4 (show 0 ≤ 16 * C ^ 2 by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hsmall (pow_nonneg ht 3)
  nlinarith only [hquart, hscaled]

/-- The exact square isolates the expected type mass `m / (2q)`. -/
theorem completed_square_identity (q m v : ℝ) (hq : 0 < q) (hm : 0 < m) :
    v / (2 * q) - v ^ 2 / (2 * m) =
      m / (8 * q ^ 2) - (v - m / (2 * q)) ^ 2 / (2 * m) := by
  have hq0 := ne_of_gt hq
  have hm0 := ne_of_gt hm
  field_simp
  ring

/-- The complete square bound retains both variances, the full defect `Q`,
and half the cubic penalty. It does not require a sign assumption on `Q`;
nonnegativity is needed only when dropping it in subsequent bounds. -/
theorem complete_square_bound (q m ε C s v w t V W Q E P A : ℝ)
    (hq : 0 < q) (hm : 0 < m) (hC : 0 ≤ C)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (ht : t = v + w) (hs : s + t = 1) (hsmall : t ≤ 1 / 48)
    (hεm : 2 ≤ ε * m) (hCsmall : 64 * C ^ 2 * t ≤ ε)
    (hE : E ≤ C * v ^ 2 / q + V / 64 + 16 * C ^ 2 * v ^ 4)
    (hP : P ≤ A + v / (2 * q) + 2 * t ^ 2 / q - ε * t ^ 3 -
      s * v ^ 2 / (2 * m) - s * W / 2 - (s / 12 - w / 2) * V + E - Q) :
    (v - m / (2 * q)) ^ 2 / (2 * m) + (V + W) / 32 + Q + ε * t ^ 3 / 2 ≤
      A + m / (8 * q ^ 2) - P + (2 + C) * t ^ 2 / q := by
  have hvt : v ≤ t := by linarith only [ht, hw]
  have hwt : w ≤ t := by linarith only [ht, hv]
  have ht0 : 0 ≤ t := hv.trans hvt
  have hroot := root_variance_coefficient s w t hs hwt hsmall
  have htype := type_variance_coefficient s t hs hsmall
  have hrootV := mul_le_mul_of_nonneg_right hroot hV
  have htypeW := mul_le_mul_of_nonneg_right htype hW
  have hVabsorb : V / 64 - (s / 12 - w / 2) * V ≤ -V / 32 := by
    linarith only [hrootV, hV]
  have hWabsorb : -s * W / 2 ≤ -W / 32 := by
    nlinarith only [htypeW, hW]
  have hcubic := type_mass_cubic_absorption m ε v t hm hv hvt hεm
  have hquartic := correction_quartic_absorption C ε v t hv hvt hCsmall
  have hv2 : v ^ 2 ≤ t ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvt) (add_nonneg ht0 hv)]
  have hCquad : C * v ^ 2 / q ≤ C * t ^ 2 / q :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv2 hC) (le_of_lt hq)
  have hmass : s * v ^ 2 / (2 * m) = v ^ 2 / (2 * m) - t * v ^ 2 / (2 * m) := by
    have hs' : s = 1 - t := by linarith only [hs]
    rw [hs']
    ring
  have hmerge : 2 * t ^ 2 / q + C * t ^ 2 / q = (2 + C) * t ^ 2 / q := by ring
  have hsquare := completed_square_identity q m v hq hm
  linarith only [hP, hE, hVabsorb, hWabsorb, hcubic, hquartic, hCquad,
    hmass, hmerge, hsquare]

end TuranUniversality.StructuralThree.LocalizationArithmetic
