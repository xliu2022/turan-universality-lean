module

public import TuranUniversality.StructuralThree.FiniteReductionLaw
public import TuranUniversality.StructuralThree.RandomReductionTransfer

@[expose] public section

/-! # Deficit and category bounds for finite reduction trees

The estimates apply directly to the finite law produced by a terminating
random reduction. Bounds need hold only at its leaves. In particular the
initial mass is controlled by a terminal penalty whenever that mass is
preserved in expectation and the score does not decrease in expectation.
-/

namespace TuranUniversality.StructuralThree.FiniteLaw

universe u
variable {α : Type u}

theorem expect_deficit (μ : FiniteLaw α) (P : α → ℝ) (P₀ F : ℝ)
    (hP : μ.All (fun a => P a ≤ F)) (hscore : P₀ ≤ μ.expect P) :
    0 ≤ μ.expect (fun a => F - P a) ∧
      μ.expect (fun a => F - P a) ≤ F - P₀ := by
  constructor
  · exact expect_nonneg (hP.imp fun a ha => sub_nonneg.mpr ha)
  · rw [expect_sub, expect_const]
    linarith

theorem linear_deficit (μ : FiniteLaw α) (P w : α → ℝ) (P₀ F c w₀ : ℝ)
    (hscore : P₀ ≤ μ.expect P) (hmass : μ.expect w = w₀)
    (hterminal : μ.All (fun a => c * w a ≤ F - P a)) :
    c * w₀ ≤ F - P₀ := by
  have h := expect_mono hterminal
  rw [expect_smul, hmass, expect_sub, expect_const] at h
  linarith

theorem mass_le_deficit (μ : FiniteLaw α) (P w : α → ℝ) (P₀ F c w₀ : ℝ)
    (hc : 0 < c) (hscore : P₀ ≤ μ.expect P) (hmass : μ.expect w = w₀)
    (hterminal : μ.All (fun a => c * w a ≤ F - P a)) :
    w₀ ≤ (F - P₀) / c := by
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  exact linear_deficit μ P w P₀ F c w₀ hscore hmass hterminal

noncomputable def badMass (μ : FiniteLaw α) (P : α → ℝ) (B η : ℝ) : ℝ :=
  μ.expect (fun a => if P a < B - η then 1 else 0)

theorem badMass_nonneg (μ : FiniteLaw α) (P : α → ℝ) (B η : ℝ) :
    0 ≤ μ.badMass P B η := by
  apply expect_nonneg (μ.all_of_forall _)
  intro a
  split_ifs <;> norm_num

theorem badMass_le_one (μ : FiniteLaw α) (P : α → ℝ) (B η : ℝ) :
    μ.badMass P B η ≤ 1 := by
  apply expect_le (μ.all_of_forall _)
  intro a
  split_ifs <;> norm_num

theorem badMass_mul_le_deficit (μ : FiniteLaw α) (P : α → ℝ) (P₀ F B η : ℝ)
    (hFB : B ≤ F) (hP : μ.All (fun a => P a ≤ F))
    (hscore : P₀ ≤ μ.expect P) :
    η * μ.badMass P B η ≤ F - P₀ := by
  apply linear_deficit μ P (fun a => if P a < B - η then 1 else 0)
    P₀ F η (μ.badMass P B η) hscore rfl
  apply hP.imp
  intro a ha
  split_ifs with hi
  · simp only [mul_one]
    linarith
  · simpa using sub_nonneg.mpr ha

theorem badMass_le_deficit (μ : FiniteLaw α) (P : α → ℝ) (P₀ F B η : ℝ)
    (hη : 0 < η) (hFB : B ≤ F) (hP : μ.All (fun a => P a ≤ F))
    (hscore : P₀ ≤ μ.expect P) :
    μ.badMass P B η ≤ (F - P₀) / η := by
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm]
  exact badMass_mul_le_deficit μ P P₀ F B η hFB hP hscore

theorem category_expect_bounds (μ : FiniteLaw α) (P Y : α → ℝ) (B η L U : ℝ)
    (hY : μ.All (fun a => 0 ≤ Y a ∧ Y a ≤ 1))
    (hnear : μ.All (fun a => B - η ≤ P a → L ≤ Y a ∧ Y a ≤ U)) :
    L * (1 - μ.badMass P B η) ≤ μ.expect Y ∧
      μ.expect Y ≤ U * (1 - μ.badMass P B η) + μ.badMass P B η := by
  have hlo : μ.All (fun a => L * (1 - (if P a < B - η then 1 else 0)) ≤ Y a) := by
    apply (hY.and hnear).imp
    intro a ha
    split_ifs with hi
    · simpa using ha.1.1
    · simpa using (ha.2 (le_of_not_gt hi)).1
  have hhi : μ.All (fun a => Y a ≤ U * (1 - (if P a < B - η then 1 else 0)) +
      (if P a < B - η then 1 else 0)) := by
    apply (hY.and hnear).imp
    intro a ha
    split_ifs with hi
    · simpa using ha.1.2
    · simpa using (ha.2 (le_of_not_gt hi)).2
  constructor
  · have h := expect_mono hlo
    simpa only [expect_smul, expect_sub, expect_const, badMass] using h
  · have h := expect_mono hhi
    simpa only [expect_add, expect_smul, expect_sub, expect_const, badMass] using h

theorem category_expect_bounds_of_deficit
    (μ : FiniteLaw α) (P Y : α → ℝ) (P₀ F B η L U : ℝ)
    (hη : 0 < η) (hFB : B ≤ F) (hP : μ.All (fun a => P a ≤ F))
    (hscore : P₀ ≤ μ.expect P) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hY : μ.All (fun a => 0 ≤ Y a ∧ Y a ≤ 1))
    (hnear : μ.All (fun a => B - η ≤ P a → L ≤ Y a ∧ Y a ≤ U)) :
    L * (1 - (F - P₀) / η) ≤ μ.expect Y ∧
      μ.expect Y ≤ U + (F - P₀) / η := by
  have hb := badMass_le_deficit μ P P₀ F B η hη hFB hP hscore
  have hbn := badMass_nonneg μ P B η
  have hy := category_expect_bounds μ P Y B η L U hY hnear
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) hL).trans hy.1
  · have hmul := mul_nonneg hU hbn
    nlinarith [hy.2]

/-- Coordinates fixed in every outcome inherit the terminal high-score
bounds as soon as the initial score reaches the high-score threshold. -/
theorem deterministic_bounds_of_high_score
    (μ : FiniteLaw α) (P z : α → ℝ) (P₀ T z₀ L U : ℝ)
    (hscore : P₀ ≤ μ.expect P) (hnear : T ≤ P₀)
    (hfixed : μ.All (fun a => z a = z₀))
    (hterminal : μ.All (fun a => T ≤ P a → L ≤ z a ∧ z a ≤ U)) :
    L ≤ z₀ ∧ z₀ ≤ U := by
  obtain ⟨a, ha, hPa⟩ := μ.exists_leaf_ge_expect P
  have h := (hterminal.of_leaf ha) (hnear.trans (hscore.trans hPa))
  simpa only [hfixed.of_leaf ha] using h

theorem cube_expect_le (μ : FiniteLaw α) (a : α → ℝ)
    (ha : μ.All (fun x => 0 ≤ a x)) :
    (μ.expect a) ^ 3 ≤ μ.expect (fun x => (a x) ^ 3) := by
  let t := μ.expect a
  have ht : 0 ≤ t := expect_nonneg ha
  have htan : μ.All (fun x => t ^ 3 + 3 * t ^ 2 * (a x - t) ≤ (a x) ^ 3) := by
    apply ha.imp
    intro x hx
    have hrem := mul_nonneg (sq_nonneg (a x - t)) (by linarith : 0 ≤ a x + 2 * t)
    nlinarith
  have h := expect_mono htan
  rw [expect_add, expect_const, expect_smul, expect_sub, expect_const] at h
  change t ^ 3 ≤ _
  change t ^ 3 + 3 * t ^ 2 * (t - t) ≤ _ at h
  simpa using h

theorem square_expect_le (μ : FiniteLaw α) (a : α → ℝ) :
    (μ.expect a) ^ 2 ≤ μ.expect (fun x => (a x) ^ 2) := by
  let t := μ.expect a
  have htan : μ.All (fun x => t ^ 2 + 2 * t * (a x - t) ≤ (a x) ^ 2) := by
    apply μ.all_of_forall
    intro x
    nlinarith [sq_nonneg (a x - t)]
  have h := expect_mono htan
  rw [expect_add, expect_const, expect_smul, expect_sub, expect_const] at h
  change t ^ 2 ≤ _
  change t ^ 2 + 2 * t * (t - t) ≤ _ at h
  simpa using h

theorem cubic_deficit (μ : FiniteLaw α) (P a : α → ℝ) (P₀ F c a₀ : ℝ)
    (hc : 0 ≤ c) (ha : μ.All (fun x => 0 ≤ a x))
    (hscore : P₀ ≤ μ.expect P) (hmass : μ.expect a = a₀)
    (hterminal : μ.All (fun x => c * (a x) ^ 3 ≤ F - P x)) :
    c * a₀ ^ 3 ≤ F - P₀ := by
  have hj := cube_expect_le μ a ha
  rw [hmass] at hj
  exact (mul_le_mul_of_nonneg_left hj hc).trans
    (linear_deficit μ P (fun x => (a x) ^ 3) P₀ F c
      (μ.expect (fun x => (a x) ^ 3)) hscore rfl hterminal)

end TuranUniversality.StructuralThree.FiniteLaw
