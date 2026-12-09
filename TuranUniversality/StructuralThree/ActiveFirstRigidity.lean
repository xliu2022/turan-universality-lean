module

public import TuranUniversality.StructuralThree.FiniteLawTransfer
public import TuranUniversality.StructuralThree.RandomMergeArithmetic

@[expose] public section

/-! # Finite active-first rigidity from the actual expected gain

After choosing an inner endpoint, let `b` be its exterior nonneighbor mass.
This module proves the quantitative consequences of the active-first
expected-score inequality, including saturation of the inner coefficient
and vanishing expected nonneighbor mass at equality. The expected-score
inequality is explicit: guarded legality and the existence of an active-first
reduction are separate obligations for an application.
-/

namespace TuranUniversality.StructuralThree.ActiveFirstRigidity

universe u
variable {α : Type u}

noncomputable def expectedGain (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ : ℝ) : ℝ :=
  (ℓ - κ) * a ^ 3 + μ.expect (fun x => ℓ * a * b x * (2 * a + b x))

theorem expectedGain_eq (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ : ℝ) :
    expectedGain μ b a κ ℓ = (ℓ - κ) * a ^ 3 +
      2 * ℓ * a ^ 2 * μ.expect b + ℓ * a * μ.expect (fun x => (b x) ^ 2) := by
  have heq := FiniteLaw.expect_congr (μ.all_of_forall (fun x =>
    (show ℓ * a * b x * (2 * a + b x) =
      2 * ℓ * a ^ 2 * b x + ℓ * a * (b x) ^ 2 by ring)))
  rw [expectedGain, heq, FiniteLaw.expect_add, FiniteLaw.expect_smul,
    FiniteLaw.expect_smul]
  ring

/-- Variation in the chosen endpoint only increases the expected merge gain. -/
theorem scalar_gain_le_expectedGain (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ : ℝ)
    (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) :
    (ℓ - κ) * a ^ 3 + ℓ * a * μ.expect b * (2 * a + μ.expect b) ≤
      expectedGain μ b a κ ℓ := by
  rw [expectedGain_eq]
  have hsq := mul_le_mul_of_nonneg_left (μ.square_expect_le b) (mul_nonneg hℓ ha)
  nlinarith

theorem expected_gain_quantitative (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ δ : ℝ)
    (ha : 0 < a) (hb : μ.All (fun x => 0 ≤ b x))
    (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ) (hgain : expectedGain μ b a κ ℓ ≤ δ) :
    ℓ - κ ≤ δ / a ^ 3 ∧ μ.expect b ≤ δ / (2 * ℓ * a ^ 2) := by
  exact RandomMergeArithmetic.upgraded_gain_quantitative ha (FiniteLaw.expect_nonneg hb)
    hℓ hκ ((scalar_gain_le_expectedGain μ b a κ ℓ ha.le hℓ.le).trans hgain)

/-- A finite near-extremizer gives explicit error bounds for both active-first
conclusions. The active mass may vary between applications. -/
theorem active_first_deficit (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ P₀ F : ℝ)
    (ha : 0 < a) (hb : μ.All (fun x => 0 ≤ b x))
    (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hscore : P₀ + expectedGain μ b a κ ℓ ≤ F) :
    ℓ - κ ≤ (F - P₀) / a ^ 3 ∧
      μ.expect b ≤ (F - P₀) / (2 * ℓ * a ^ 2) := by
  apply expected_gain_quantitative μ b a κ ℓ (F - P₀) ha hb hℓ hκ
  linarith

theorem active_first_weighted_nonneighbor_deficit
    (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ P₀ F : ℝ)
    (ha : 0 < a) (hb : μ.All (fun x => 0 ≤ b x))
    (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hscore : P₀ + expectedGain μ b a κ ℓ ≤ F) :
    a * μ.expect b ≤ (F - P₀) / (2 * ℓ * a) := by
  have hbnd := (active_first_deficit μ b a κ ℓ P₀ F ha hb hℓ hκ hscore).2
  have hbnd' := (le_div_iff₀ (by positivity : 0 < 2 * ℓ * a ^ 2)).mp hbnd
  apply (le_div_iff₀ (by positivity : 0 < 2 * ℓ * a)).mpr
  nlinarith

/-- At an exact finite extremizer the coefficient saturates and the expected
exterior nonneighbor mass vanishes. This does not assert an infinite-limit
sampling or guarded-legality theorem. -/
theorem active_first_rigidity (μ : FiniteLaw α) (b : α → ℝ) (a κ ℓ F : ℝ)
    (ha : 0 < a) (hb : μ.All (fun x => 0 ≤ b x))
    (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hscore : F + expectedGain μ b a κ ℓ ≤ F) :
    κ = ℓ ∧ μ.expect b = 0 := by
  have h := active_first_deficit μ b a κ ℓ F F ha hb hℓ hκ hscore
  simp only [sub_self, zero_div] at h
  have hb0 := FiniteLaw.expect_nonneg hb
  constructor <;> linarith

end TuranUniversality.StructuralThree.ActiveFirstRigidity
