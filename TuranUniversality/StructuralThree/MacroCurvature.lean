module

public import TuranUniversality.StructuralThree.MacroPolarization
public import TuranUniversality.StructuralThree.CorrectionCurvature
public import TuranUniversality.StructuralThree.CurvatureFiniteSums
public import TuranUniversality.StructuralThree.CurvatureArithmetic

@[expose] public section

/-! # Uniform negative macro variation at explicit thresholds

The actual finite-sum estimates control the quadratic form of the cubic
macro polynomial. Its exact midpoint identity yields a quantitative gain
between distinct block-constant probability points in the small box.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

namespace MacroPolarization

variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [Fintype Kinds]

/-- The root/type body has a uniform three-quarter negative margin in the
coordinate box, with only a linear root-count threshold in the type count. -/
theorem baseSecondVariation_le (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ i, 0 ≤ z i) (hzq : ∀ i, z i ≤ 2 / (Fintype.card Roots : ℝ))
    (hy : ∀ A, 0 ≤ y A) (hyq : ∀ A, y A ≤ 1 / (Fintype.card Roots : ℝ))
    (hs : rootMass z ≤ 1)
    (hsize : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ)) :
    baseSecondVariation z y dz dy ≤ -(3 / 4 : ℝ) *
      ((∑ A, (dy A) ^ 2) + ∑ i, (dz i) ^ 2) := by
  have hqpos : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hvq : typeMass y ≤ (Fintype.card Kinds : ℝ) / (Fintype.card Roots : ℝ) := by
    calc
      typeMass y ≤ ∑ _A : Kinds, 1 / (Fintype.card Roots : ℝ) :=
        Finset.sum_le_sum fun A _ => hyq A
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hrz : -(2 * typeMass dy * (∑ i, z i * dz i)) ≤
      (∑ A, (dy A) ^ 2) / 8 + 16 * (Fintype.card Kinds : ℝ) /
        (Fintype.card Roots : ℝ) * ∑ i, (dz i) ^ 2 := by
    have h := (neg_le_abs _).trans
      (CurvatureFiniteSums.abs_root_cross_le dy dz z (2 / (Fintype.card Roots : ℝ)) hz hs hzq)
    convert h using 1
    · rfl
    · ring
  have hrzz := CurvatureFiniteSums.weighted_sum_sq_le dz z
    (2 / (Fintype.card Roots : ℝ)) hzq
  have hry : 2 * typeMass dy * (∑ A, y A * dy A) ≤
      2 * (Fintype.card Kinds : ℝ) / (Fintype.card Roots : ℝ) * ∑ A, (dy A) ^ 2 := by
    have h := (le_abs_self _).trans
      (CurvatureFiniteSums.abs_type_cross_le dy y (1 / (Fintype.card Roots : ℝ)) hy hyq)
    convert h using 1
    · rfl
    · ring
  exact CurvatureArithmetic.base_bound (Fintype.card Roots) (Fintype.card Kinds)
    (typeMass y) (typeMass dy) (∑ A, (dy A) ^ 2) (∑ i, (dz i) ^ 2)
    (∑ i, z i * dz i) (∑ i, z i * (dz i) ^ 2) (∑ A, y A * dy A)
    hqpos (Nat.cast_nonneg _) hv hvq
    (Finset.sum_nonneg fun A _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    hsize hrz hrzz hry

end MacroPolarization

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The explicit quadratic variation of the actual macro polynomial on its
block-constant probability hyperplane. -/
noncomputable def macroSecondVariation (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) : ℝ :=
  MacroPolarization.baseSecondVariation z y dz dy + S.correctionSecondVariation z y dz dy

/-- The actual module correction consumes at most a quarter of the squared
direction norm when the root count dominates the fixed module parameters. -/
theorem correction_curvature_bound (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ i, 0 ≤ z i) (hzq : ∀ i, z i ≤ 2 / (Fintype.card Roots : ℝ))
    (hy : ∀ A, 0 ≤ y A) (hyq : ∀ A, y A ≤ 1 / (Fintype.card Roots : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hsize : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    S.correctionSecondVariation z y dz dy ≤
      ((∑ A, (dy A) ^ 2) + ∑ i, (dz i) ^ 2) / 4 := by
  have hqpos : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hE : S.correctionSecondVariation z y dz dy ≤
      ((Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1)) /
        (Fintype.card Roots : ℝ) *
        (5 * L * (∑ A, (dy A) ^ 2) + (Fintype.card Kinds : ℝ) * ∑ i, (dz i) ^ 2) := by
    convert S.correctionSecondVariation_le z y dz dy
      (2 / (Fintype.card Roots : ℝ)) (1 / (Fintype.card Roots : ℝ)) L
      (by positivity) (by positivity) hz hzq hy hyq hL using 1
    ring
  apply CurvatureArithmetic.correction_bound (Fintype.card Roots)
    ((Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1)) L
    (Fintype.card Kinds) (∑ A, (dy A) ^ 2) (∑ i, (dz i) ^ 2)
    (S.correctionSecondVariation z y dz dy) hqpos (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun A _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ hE
  convert hsize using 1
  ring

/-- The actual combined quadratic variation is bounded above by minus half
the full squared direction norm throughout the localized coordinate box. -/
theorem macroSecondVariation_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ i, 0 ≤ z i) (hzq : ∀ i, z i ≤ 2 / (Fintype.card Roots : ℝ))
    (hy : ∀ A, 0 ≤ y A) (hyq : ∀ A, y A ≤ 1 / (Fintype.card Roots : ℝ))
    (hs : rootMass z ≤ 1) (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    S.macroSecondVariation z y dz dy ≤ -(1 / 2 : ℝ) *
      ((∑ A, (dy A) ^ 2) + ∑ i, (dz i) ^ 2) :=
  CurvatureArithmetic.combined_bound _ _ _ _
    (MacroPolarization.baseSecondVariation_le z y dz dy hq hz hzq hy hyq hs hbase)
    (S.correction_curvature_bound z y dz dy L hq hz hzq hy hyq hL hcorr)

/-- The same bound controls the centered root direction used in the
manuscript, since centering can only decrease its squared norm. -/
theorem macroSecondVariation_le_centered (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ i, 0 ≤ z i) (hzq : ∀ i, z i ≤ 2 / (Fintype.card Roots : ℝ))
    (hy : ∀ A, 0 ≤ y A) (hyq : ∀ A, y A ≤ 1 / (Fintype.card Roots : ℝ))
    (hs : rootMass z ≤ 1) (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    S.macroSecondVariation z y dz dy ≤ -(1 / 2 : ℝ) *
      ((∑ A, (dy A) ^ 2) + rootVariance Finset.univ dz) := by
  have h := S.macroSecondVariation_le z y dz dy L hq hz hzq hy hyq hs hL hbase hcorr
  have hm := root_second_moment dz hq
  have hshift : 0 ≤ (rootMass dz) ^ 2 / (Fintype.card Roots : ℝ) := by positivity
  linarith

/-- The exact midpoint identity for actual macro scores. No positivity or
localization is assumed in this identity. -/
theorem phi_midpoint_identity (S : ScalarData Roots Kinds Modules)
    (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ)
    (hz₀ : S.BlockConstant z₀) (hz₁ : S.BlockConstant z₁)
    (hm₀ : rootMass z₀ + typeMass y₀ = 1) (hm₁ : rootMass z₁ + typeMass y₁ = 1) :
    S.phi (MacroPolarization.midpoint z₀ z₁) (MacroPolarization.midpoint y₀ y₁) -
      (S.phi z₀ y₀ + S.phi z₁ y₁) / 2 =
      -S.macroSecondVariation (MacroPolarization.midpoint z₀ z₁)
        (MacroPolarization.midpoint y₀ y₁) (MacroPolarization.direction z₀ z₁)
        (MacroPolarization.direction y₀ y₁) / 8 := by
  have hzm : S.BlockConstant (MacroPolarization.midpoint z₀ z₁) := by
    intro i j hij
    dsimp [MacroPolarization.midpoint]
    rw [hz₀ i j hij, hz₁ i j hij]
  have hr := MacroPolarization.typeMass_midpoint z₀ z₁
  change rootMass (MacroPolarization.midpoint z₀ z₁) = (rootMass z₀ + rootMass z₁) / 2 at hr
  have hy := MacroPolarization.typeMass_midpoint y₀ y₁
  have hmm : rootMass (MacroPolarization.midpoint z₀ z₁) +
      typeMass (MacroPolarization.midpoint y₀ y₁) = 1 := by linarith
  rw [S.phi_eq_base_add_correction _ _ hzm hmm,
    S.phi_eq_base_add_correction _ _ hz₀ hm₀, S.phi_eq_base_add_correction _ _ hz₁ hm₁]
  have hb := MacroPolarization.base_midpoint_identity z₀ z₁ y₀ y₁
  have hc := S.correction_midpoint_identity z₀ z₁ y₀ y₁
  change S.correction (MacroPolarization.midpoint z₀ z₁) (MacroPolarization.midpoint y₀ y₁) -
    (S.correction z₀ y₀ + S.correction z₁ y₁) / 2 =
    -S.correctionSecondVariation (MacroPolarization.midpoint z₀ z₁)
      (MacroPolarization.midpoint y₀ y₁) (MacroPolarization.direction z₀ z₁)
      (MacroPolarization.direction y₀ y₁) / 8 at hc
  unfold macroSecondVariation
  linarith only [hb, hc]

end ScalarData

end TuranUniversality.StructuralThree
