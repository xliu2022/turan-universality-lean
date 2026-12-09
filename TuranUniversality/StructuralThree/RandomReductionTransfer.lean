module

public import TuranUniversality.Hypergraph.Polynomial

@[expose] public section

/-! # Quantitative transfer through finite random reductions

These results use a finite probability vector and explicit score and mass
expectations. They transfer terminal score deficits to the original model,
control the probability of leaving a high-score region, and recover bounds
for the original category masses. No legality or reduction hypothesis is
hidden in these statements: an application must supply the actual finite
law, its score inequality, and its conserved quantities.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.RandomReductionTransfer

universe u
variable {ι : Type u} [Fintype ι]

noncomputable def mean (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

theorem mean_const (p : ι → ℝ) (hp : ∑ i, p i = 1) (c : ℝ) :
    mean p (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, hp, one_mul]

theorem mean_add (p f g : ι → ℝ) :
    mean p (fun i => f i + g i) = mean p f + mean p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p f g : ι → ℝ) :
    mean p (fun i => f i - g i) = mean p f - mean p g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (p f : ι → ℝ) (c : ℝ) :
    mean p (fun i => c * f i) = c * mean p f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mean_nonneg (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ mean p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)

theorem mean_mono (p f g : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hfg : ∀ i, f i ≤ g i) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hp i)

/-- The expected terminal deficit is paid for by the initial deficit. -/
theorem mean_deficit (p P : ι → ℝ) (P₀ F : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hP : ∀ i, P i ≤ F) (hscore : P₀ ≤ mean p P) :
    0 ≤ mean p (fun i => F - P i) ∧
      mean p (fun i => F - P i) ≤ F - P₀ := by
  constructor
  · exact mean_nonneg p _ hp fun i => sub_nonneg.mpr (hP i)
  · rw [mean_sub, mean_const p hsum]
    linarith

/-- Any terminal linear deficit estimate transfers through a conserved
expected mass. The constant need not be positive until division is used. -/
theorem linear_deficit (p P w : ι → ℝ) (P₀ F c w₀ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hscore : P₀ ≤ mean p P) (hmass : mean p w = w₀)
    (hterminal : ∀ i, c * w i ≤ F - P i) :
    c * w₀ ≤ F - P₀ := by
  have h := mean_mono p _ _ hp hterminal
  rw [mean_mul, hmass, mean_sub, mean_const p hsum] at h
  linarith

theorem mass_le_deficit (p P w : ι → ℝ) (P₀ F c w₀ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hc : 0 < c) (hscore : P₀ ≤ mean p P) (hmass : mean p w = w₀)
    (hterminal : ∀ i, c * w i ≤ F - P i) :
    w₀ ≤ (F - P₀) / c := by
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact linear_deficit p P w P₀ F c w₀ hp hsum hscore hmass hterminal

noncomputable def badMass (p P : ι → ℝ) (B η : ℝ) : ℝ :=
  mean p (fun i => if P i < B - η then 1 else 0)

theorem badMass_nonneg (p P : ι → ℝ) (B η : ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ badMass p P B η := by
  apply mean_nonneg p _ hp
  intro i
  split_ifs <;> norm_num

theorem badMass_le_one (p P : ι → ℝ) (B η : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    badMass p P B η ≤ 1 := by
  rw [← mean_const p hsum 1]
  apply mean_mono p _ _ hp
  intro i
  split_ifs <;> norm_num

/-- A terminal point below the threshold costs at least `η` of deficit. -/
theorem badMass_mul_le_deficit (p P : ι → ℝ) (P₀ F B η : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hFB : B ≤ F) (hP : ∀ i, P i ≤ F) (hscore : P₀ ≤ mean p P) :
    η * badMass p P B η ≤ F - P₀ := by
  apply linear_deficit p P (fun i => if P i < B - η then 1 else 0)
    P₀ F η (badMass p P B η) hp hsum hscore rfl
  intro i
  split_ifs with hi
  · simp only [mul_one]
    linarith
  · simp only [mul_zero]
    exact sub_nonneg.mpr (hP i)

theorem badMass_le_deficit (p P : ι → ℝ) (P₀ F B η : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hη : 0 < η) (hFB : B ≤ F) (hP : ∀ i, P i ≤ F)
    (hscore : P₀ ≤ mean p P) :
    badMass p P B η ≤ (F - P₀) / η := by
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm]
  exact badMass_mul_le_deficit p P P₀ F B η hp hsum hFB hP hscore

/-- Category mass bounds on the high-score event yield quantitative bounds
for the original mass, with only the bad-event probability lost. -/
theorem category_mean_bounds (p P Y : ι → ℝ) (B η L U : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hY : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1)
    (hnear : ∀ i, B - η ≤ P i → L ≤ Y i ∧ Y i ≤ U) :
    L * (1 - badMass p P B η) ≤ mean p Y ∧
      mean p Y ≤ U * (1 - badMass p P B η) + badMass p P B η := by
  have hlo : ∀ i, L * (1 - (if P i < B - η then 1 else 0)) ≤ Y i := by
    intro i
    split_ifs with hi
    · simpa using (hY i).1
    · simpa using (hnear i (le_of_not_gt hi)).1
  have hhi : ∀ i, Y i ≤ U * (1 - (if P i < B - η then 1 else 0)) +
      (if P i < B - η then 1 else 0) := by
    intro i
    split_ifs with hi
    · simpa using (hY i).2
    · simpa using (hnear i (le_of_not_gt hi)).2
  constructor
  · have h := mean_mono p _ _ hp hlo
    simpa only [mean_mul, mean_sub, mean_const p hsum, badMass] using h
  · have h := mean_mono p _ _ hp hhi
    simpa only [mean_add, mean_mul, mean_sub, mean_const p hsum, badMass] using h

theorem category_mean_bounds_of_deficit (p P Y : ι → ℝ) (P₀ F B η L U : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hη : 0 < η) (hFB : B ≤ F) (hP : ∀ i, P i ≤ F)
    (hscore : P₀ ≤ mean p P) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hY : ∀ i, 0 ≤ Y i ∧ Y i ≤ 1)
    (hnear : ∀ i, B - η ≤ P i → L ≤ Y i ∧ Y i ≤ U) :
    L * (1 - (F - P₀) / η) ≤ mean p Y ∧
      mean p Y ≤ U + (F - P₀) / η := by
  have hb := badMass_le_deficit p P P₀ F B η hp hsum hη hFB hP hscore
  have hbn := badMass_nonneg p P B η hp
  have hy := category_mean_bounds p P Y B η L U hp hsum hY hnear
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) hL).trans hy.1
  · have hmul := mul_nonneg hU hbn
    nlinarith [hy.2]

/-- Cubic Jensen proved directly from the nonnegative tangent remainder
`(a - t)^2 * (a + 2*t)`. -/
theorem cube_mean_le (p a : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (ha : ∀ i, 0 ≤ a i) :
    (mean p a) ^ 3 ≤ mean p (fun i => (a i) ^ 3) := by
  let t := mean p a
  have ht : 0 ≤ t := mean_nonneg p a hp ha
  have htan : ∀ i, t ^ 3 + 3 * t ^ 2 * (a i - t) ≤ (a i) ^ 3 := by
    intro i
    have hrem := mul_nonneg (sq_nonneg (a i - t)) (by linarith [ha i] : 0 ≤ a i + 2 * t)
    nlinarith
  have h := mean_mono p _ _ hp htan
  rw [mean_add, mean_const p hsum, mean_mul, mean_sub, mean_const p hsum] at h
  change t ^ 3 ≤ _
  change t ^ 3 + 3 * t ^ 2 * (t - t) ≤ _ at h
  simpa using h

/-- A terminal cubic penalty controls the cube of the original expected
active mass, not merely the expected terminal mass. -/
theorem cubic_deficit (p P a : ι → ℝ) (P₀ F c a₀ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i)
    (hscore : P₀ ≤ mean p P) (hmass : mean p a = a₀)
    (hterminal : ∀ i, c * (a i) ^ 3 ≤ F - P i) :
    c * a₀ ^ 3 ≤ F - P₀ := by
  have hj := cube_mean_le p a hp hsum ha
  rw [hmass] at hj
  exact (mul_le_mul_of_nonneg_left hj hc).trans
    (linear_deficit p P (fun i => (a i) ^ 3) P₀ F c
      (mean p (fun i => (a i) ^ 3)) hp hsum hscore rfl hterminal)

end TuranUniversality.StructuralThree.RandomReductionTransfer
