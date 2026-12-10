module

public import TuranUniversality.StructuralThree.ClockedSamplingThresholds

@[expose] public section

/-! # Uniform numerical choices for actual independent class sampling

The sample count is chosen first, then a small class cutoff, then the
original score tolerance.  The two residual-mass branches have explicit
coverage bounds under these choices.  All constants are independent of
the original finite carrier.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingSettings

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def coefficient (N : ℕ) (τ b : ℝ) : ℝ := 1 / τ^2 + 2 * N / (τ * b) + (N : ℝ)^2 / b^2

theorem coefficient_pos (N : ℕ) (τ b : ℝ) (hτ : 0 < τ) (hb : 0 < b) :
    0 < coefficient N τ b := by
  have h1 : 0 < 1 / τ^2 := by positivity
  have h2 : 0 ≤ 2 * (N : ℝ) / (τ * b) := by positivity
  have h3 : 0 ≤ (N : ℝ)^2 / b^2 := by positivity
  unfold coefficient
  linarith

theorem large_residual_bound (N : ℕ) (τ b₀ b D : ℝ)
    (hτ : 0 < τ) (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hD : 0 ≤ D) :
    D / τ^2 + 2*N*D/(τ*b) + (N : ℝ)^2*(D+τ*b)/b^2 ≤
      coefficient N τ b₀ * D + (N : ℝ)^2 * τ / b₀ := by
  have hbpos := hb₀.trans_le hb
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmixed := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hD (mul_pos hτ hb₀) (mul_le_mul_of_nonneg_left hb hτ.le))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)
  have hres := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hD (sq_pos_of_pos hb₀) (pow_le_pow_left₀ hb₀.le hb 2))
    (sq_nonneg (N : ℝ))
  have hsame := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hτ.le hb₀ hb) (sq_nonneg (N : ℝ))
  have hexpand : D / τ^2 + 2*N*D/(τ*b) + (N : ℝ)^2*(D+τ*b)/b^2 =
      D / τ^2 + (2*N)*(D/(τ*b)) + (N : ℝ)^2*(D/b^2) + (N : ℝ)^2*(τ/b) := by
    field_simp [ne_of_gt hτ, ne_of_gt hbpos]
    ring
  rw [hexpand]
  calc
    _ ≤ D / τ^2 + (2*N)*(D/(τ*b₀)) + (N : ℝ)^2*(D/b₀^2) + (N : ℝ)^2*(τ/b₀) := by
      linarith
    _ = _ := by unfold coefficient; ring

structure Settings (p : Parameters) (β : BinaryWord) (F δ ε η : ℝ) where
  count : ℕ
  count_pos : 0 < count
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  cutoff_inner : cutoff ≤ ClockedInnerLimits.massFloor p β F
  cutoff_macro : cutoff ≤ η / 2
  smallResidual : ℝ
  smallResidual_pos : 0 < smallResidual
  smallResidual_exterior : smallResidual ≤ ClockedSamplingMargins.exteriorFloor p / 4
  smallResidual_score : smallResidual ≤ δ * ε / 64
  classError : ℝ
  classError_pos : 0 < classError
  classError_score : classError ≤ δ * ε / 64
  sourceTolerance : ℝ
  sourceTolerance_pos : 0 < sourceTolerance
  sourceTolerance_errors : sourceTolerance ≤ ClockedSamplingThresholds.tolerance p β F classError
  sourceTolerance_score : sourceTolerance ≤ δ * ε / 64
  residual_score : (1 / 2 : ℝ) / count ≤ δ * ε / 64
  residual_macro : 1 / (count : ℝ) < η / 2
  coverage_small : 4 * classError / cutoff^2 ≤ ε / 4
  coverage_large : coefficient count cutoff smallResidual * classError +
    (count : ℝ)^2 * cutoff / smallResidual ≤ ε / 4

theorem exists_settings (p : Parameters) (β : BinaryWord) (F δ ε η : ℝ)
    (hF : p.scalar.macroMaximum < F) (hδ : 0 < δ) (hε : 0 < ε) (hη : 0 < η) :
    Nonempty (Settings p β F δ ε η) := by
  have hδε : 0 < δ * ε := mul_pos hδ hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (64 / (δ * ε)) (4 / η))
  have hN₁ : 64 / (δ * ε) < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hN₂ : 4 / η < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hNpos : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 64 / (δ * ε)).trans hN₁
  have hNnat : 0 < N := Nat.cast_pos.mp hNpos
  have hNscore : (1 / 2 : ℝ) / N ≤ δ * ε / 64 := by
    have hmul := (div_lt_iff₀ hδε).mp hN₁
    apply (div_le_iff₀ hNpos).mpr
    nlinarith
  have hNmacro : 1 / (N : ℝ) < η / 2 := by
    have hmul := (div_lt_iff₀ hη).mp hN₂
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith
  let b := min (ClockedSamplingMargins.exteriorFloor p / 4) (δ * ε / 64)
  have hb : 0 < b := lt_min (by exact div_pos (ClockedSamplingMargins.exteriorFloor_pos p) (by norm_num))
    (by positivity)
  let τ := min (ClockedInnerLimits.massFloor p β F / 2)
    (min (η / 4) (b * ε / (16 * (N : ℝ)^2)))
  have hm := ClockedInnerLimits.massFloor_pos p β F hF
  have hτ : 0 < τ := lt_min (half_pos hm) (lt_min (by positivity) (by positivity))
  have htinner : τ ≤ ClockedInnerLimits.massFloor p β F :=
    (min_le_left _ _).trans (by linarith)
  have htmacro : τ ≤ η / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have htres : τ ≤ b * ε / (16 * (N : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
  let q := coefficient N τ b
  have hq : 0 < q := coefficient_pos N τ b hτ hb
  let e := min (δ * ε / 64) (min (ε * τ^2 / 16) (ε / (16*q)))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hescore : e ≤ δ * ε / 64 := min_le_left _ _
  have hesmall : e ≤ ε * τ^2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have helarge : e ≤ ε / (16*q) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 4 * e / τ^2 ≤ ε / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hτ)).mpr
    linarith
  have hqerr : q * e ≤ ε / 16 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num) hq)).mp helarge
    nlinarith
  have hcoll : (N : ℝ)^2 * τ / b ≤ ε / 16 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hNpos))).mp htres
    apply (div_le_iff₀ hb).mpr
    nlinarith
  let σ := min (ClockedSamplingThresholds.tolerance p β F e) (δ * ε / 64)
  have hσ : 0 < σ := lt_min (ClockedSamplingThresholds.tolerance_pos p β F e hF he) (by positivity)
  exact ⟨{
    count := N
    count_pos := hNnat
    cutoff := τ
    cutoff_pos := hτ
    cutoff_inner := htinner
    cutoff_macro := htmacro
    smallResidual := b
    smallResidual_pos := hb
    smallResidual_exterior := min_le_left _ _
    smallResidual_score := min_le_right _ _
    classError := e
    classError_pos := he
    classError_score := hescore
    sourceTolerance := σ
    sourceTolerance_pos := hσ
    sourceTolerance_errors := min_le_left _ _
    sourceTolerance_score := min_le_right _ _
    residual_score := hNscore
    residual_macro := hNmacro
    coverage_small := hsmall
    coverage_large := by change q*e + (N : ℝ)^2*τ/b ≤ ε/4; linarith
  }⟩

end TuranUniversality.StructuralThree.ClockedSamplingSettings
