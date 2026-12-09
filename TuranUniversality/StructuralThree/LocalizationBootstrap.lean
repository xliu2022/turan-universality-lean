module

public import TuranUniversality.StructuralThree.CoarseEnvelope

@[expose] public section

/-! # Effective scalar bootstrap for fine localization

These elementary estimates turn a cubic cost with a quadratic error into an
explicit inverse-root-count bound. All constants are given by formulas. The
input cost inequality is supplied by the proved graph/scalar envelope.
-/

namespace TuranUniversality.StructuralThree.LocalizationBootstrap

open Weighted

noncomputable def radius (ε C₀ C₁ : ℝ) : ℝ := 1 + 2 * (C₀ + C₁) / ε

noncomputable def budget (ε C₀ C₁ : ℝ) : ℝ := C₀ + C₁ * (radius ε C₀ C₁) ^ 2

theorem radius_nonneg (ε C₀ C₁ : ℝ) (hε : 0 < ε) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    0 ≤ radius ε C₀ C₁ := by unfold radius; positivity

theorem budget_nonneg (ε C₀ C₁ : ℝ) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) :
    0 ≤ budget ε C₀ C₁ := by unfold budget; positivity

/-- The first mass bound applies to any score below the proved coarse envelope. -/
theorem coarse_mass_sq_bound (q ε s t V A P : ℝ)
    (hq : 0 < q) (hε : 0 < ε) (hs : 0 ≤ s) (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hmass : s + t = 1) (hscore : A ≤ P)
    (hbudget : P ≤ A + t / (2 * q) + t ^ 2 / q - ε * t ^ 3 - s / 12 * V) :
    t ^ 2 ≤ 3 / (2 * ε * q) := by
  have ht1 : t ≤ 1 := by linarith
  have hloss : 0 ≤ s / 12 * V := by positivity
  have hcube : ε * t ^ 3 ≤ t / (2 * q) + t ^ 2 / q := by linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht2q : t ^ 2 / q ≤ t / q := div_le_div_of_nonneg_right ht2 hq.le
  have hlinear : ε * t ^ 3 ≤ 3 * t / (2 * q) := by
    have heq : t / (2 * q) + t / q = 3 * t / (2 * q) := by ring
    linarith
  by_cases hzero : t = 0
  · rw [hzero]
    simpa using (show (0 : ℝ) ≤ 3 / (2 * ε * q) by positivity)
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    have hcancel : ε * t ^ 2 ≤ 3 / (2 * q) := by
      apply (mul_le_mul_iff_right₀ htpos).mp
      convert hlinear using 1 <;> ring
    apply (le_div_iff₀ (by positivity : 0 < 2 * ε * q)).mpr
    have hclear := (le_div_iff₀ (by positivity : 0 < 2 * q)).mp hcancel
    convert hclear using 1
    ring

/-- A cubic dominates a fixed quadratic once its argument exceeds an explicit radius. -/
theorem cubic_bound (ε C₀ C₁ T : ℝ) (hε : 0 < ε) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (hcost : ε * T ^ 3 / 2 ≤ C₁ * T ^ 2 + C₀) : T ≤ radius ε C₀ C₁ := by
  by_cases hT : T ≤ 1
  · exact hT.trans (by unfold radius; exact le_add_of_nonneg_right (by positivity))
  · have hTpos : 0 < T := by linarith
    have hT₂ : 1 ≤ T ^ 2 := by nlinarith
    have hconstant := mul_le_mul_of_nonneg_left hT₂ h₀
    have hcancel : ε * T / 2 ≤ C₀ + C₁ := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hTpos)).mp
      nlinarith only [hcost, hconstant]
    have hbound : T ≤ 2 * (C₀ + C₁) / ε := by
      apply (le_div_iff₀ hε).mpr
      linarith
    unfold radius
    linarith

/-- The inverse-q mass bound and inverse-q-cubed error bound follow together. -/
theorem mass_and_error_bound (q ε C₀ C₁ t X : ℝ)
    (hq : 0 < q) (hε : 0 < ε) (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁)
    (ht : 0 ≤ t) (hX : 0 ≤ X)
    (hcost : X + ε * t ^ 3 / 2 ≤ C₀ / q ^ 3 + C₁ * t ^ 2 / q) :
    t ≤ radius ε C₀ C₁ / q ∧ X ≤ budget ε C₀ C₁ / q ^ 3 := by
  have hq₀ := ne_of_gt hq
  have hscaled := mul_le_mul_of_nonneg_right hcost (pow_nonneg hq.le 3)
  have hrhs : (C₀ / q ^ 3 + C₁ * t ^ 2 / q) * q ^ 3 =
      C₀ + C₁ * (q * t) ^ 2 := by field_simp
  have hlhs : (X + ε * t ^ 3 / 2) * q ^ 3 =
      X * q ^ 3 + ε * (q * t) ^ 3 / 2 := by ring
  rw [hrhs, hlhs] at hscaled
  have hXscaled : 0 ≤ X * q ^ 3 := by positivity
  have hcubic : ε * (q * t) ^ 3 / 2 ≤ C₁ * (q * t) ^ 2 + C₀ := by linarith
  have hT := cubic_bound ε C₀ C₁ (q * t) hε h₀ h₁ hcubic
  constructor
  · apply (le_div_iff₀ hq).mpr
    nlinarith only [hT]
  · apply (le_div_iff₀ (pow_pos hq 3)).mpr
    have hTnonneg : 0 ≤ q * t := mul_nonneg hq.le ht
    have hRnonneg := radius_nonneg ε C₀ C₁ hε h₀ h₁
    have hsquare : (q * t) ^ 2 ≤ (radius ε C₀ C₁) ^ 2 := by nlinarith
    have hquadratic := mul_le_mul_of_nonneg_left hsquare h₁
    have hreward : 0 ≤ ε * (q * t) ^ 3 / 2 := by positivity
    unfold budget
    linarith

/-- A coarse mass estimate gives the two smallness conditions needed for
absorption, at explicit thresholds depending only on the fixed constants. -/
theorem smallness_of_coarse (q ε C t : ℝ) (hq : 0 < q) (hε : 0 < ε)
    (hcoarse : t ^ 2 ≤ 3 / (2 * ε * q))
    (hsize : 3456 ≤ ε * q) (hquartic : 6144 * C ^ 4 ≤ ε ^ 3 * q) :
    t ≤ 1 / 48 ∧ 64 * C ^ 2 * t ≤ ε := by
  have hclear := (le_div_iff₀ (by positivity : 0 < 2 * ε * q)).mp hcoarse
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2 * t ^ 2 by positivity)
    have hsquare : t ^ 2 ≤ (1 / 48 : ℝ) ^ 2 := by nlinarith only [hclear, hmul]
    exact le_of_sq_le_sq hsquare (by norm_num)
  · have hmul := mul_le_mul_of_nonneg_right hquartic (show 0 ≤ 2 * t ^ 2 by positivity)
    have hmul₂ := mul_le_mul_of_nonneg_right hclear (sq_nonneg ε)
    have hsquare : (64 * C ^ 2 * t) ^ 2 ≤ ε ^ 2 := by nlinarith only [hmul, hmul₂]
    exact le_of_sq_le_sq hsquare hε.le

end TuranUniversality.StructuralThree.LocalizationBootstrap
