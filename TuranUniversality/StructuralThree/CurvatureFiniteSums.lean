module

public import TuranUniversality.StructuralThree.CorrectionBounds

@[expose] public section

/-!
# Finite-sum estimates for macro curvature

All directions may be signed. The cross-term estimates use actual finite sums
and coordinate caps; they also cover empty index types. The root cross term is
proved by a weighted pairwise inequality, so no square roots or nonempty-index
assumptions are needed.
-/

namespace TuranUniversality.StructuralThree.CurvatureFiniteSums

open scoped BigOperators

universe u v

/-- Cauchy--Schwarz against the constant-one vector, including the empty case. -/
theorem sum_sq_le_card_mul_sum_sq {I : Type u} [Fintype I] (x : I → ℝ) :
    (∑ i, x i) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, (x i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1 : ℝ)) x

/-- A coordinate cap bounds the weighted square sum; weights may be signed. -/
theorem weighted_sum_sq_le {I : Type u} [Fintype I] (dx z : I → ℝ) (a : ℝ)
    (ha : ∀ i, z i ≤ a) : (∑ i, z i * (dx i) ^ 2) ≤ a * ∑ i, (dx i) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

private theorem abs_cross_le_of_pointwise {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    (du : I → ℝ) (dv z : J → ℝ) (F : I → ℝ) (G : J → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hpoint : ∀ i j, |2 * du i * dv j| ≤ F i + G j) :
    |2 * (∑ i, du i) * (∑ j, z j * dv j)| ≤
      (∑ j, z j) * (∑ i, F i) + (Fintype.card I : ℝ) * ∑ j, z j * G j := by
  have hexpand : 2 * (∑ i, du i) * (∑ j, z j * dv j) =
      ∑ i, ∑ j, z j * (2 * du i * dv j) := by
    calc
      2 * (∑ i, du i) * (∑ j, z j * dv j) =
          (∑ i, 2 * du i) * (∑ j, z j * dv j) := by rw [Finset.mul_sum Finset.univ du 2]
      _ = ∑ i, (2 * du i) * (∑ j, z j * dv j) := by rw [Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hsum (i : I) : (∑ j, z j * (F i + G j)) =
      (∑ j, z j) * F i + ∑ j, z j * G j := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hexpand]
  calc
    |∑ i, ∑ j, z j * (2 * du i * dv j)| ≤
        ∑ i, |∑ j, z j * (2 * du i * dv j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |z j * (2 * du i * dv j)| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, z j * (F i + G j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hz j)]
      exact mul_le_mul_of_nonneg_left (hpoint i j) (hz j)
    _ = _ := by
      simp_rw [hsum]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The root/type cross term can be absorbed with a fixed one-eighth type budget. -/
theorem abs_root_cross_le {Roots : Type u} {Kinds : Type v} [Fintype Roots] [Fintype Kinds]
    (dy : Kinds → ℝ) (dz z : Roots → ℝ) (a : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hsum : (∑ i, z i) ≤ 1) (ha : ∀ i, z i ≤ a) :
    |2 * (∑ A, dy A) * (∑ i, z i * dz i)| ≤
      (∑ A, (dy A) ^ 2) / 8 + 8 * (Fintype.card Kinds : ℝ) * a * ∑ i, (dz i) ^ 2 := by
  have hpoint (A : Kinds) (i : Roots) :
      |2 * dy A * dz i| ≤ (dy A) ^ 2 / 8 + 8 * (dz i) ^ 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (dy A + 8 * dz i)]
    · nlinarith only [sq_nonneg (dy A - 8 * dz i)]
  have h := abs_cross_le_of_pointwise dy dz z (fun A => (dy A) ^ 2 / 8)
    (fun i => 8 * (dz i) ^ 2) hz hpoint
  have hG : (∑ i, z i * (8 * (dz i) ^ 2)) = 8 * ∑ i, z i * (dz i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← Finset.sum_div, hG] at h
  have hY : 0 ≤ (∑ A, (dy A) ^ 2) / 8 := by positivity
  have hmass := mul_le_mul_of_nonneg_right hsum hY
  have hroot := mul_le_mul_of_nonneg_left (weighted_sum_sq_le dz z a ha)
    (show 0 ≤ 8 * (Fintype.card Kinds : ℝ) by positivity)
  nlinarith only [h, hmass, hroot]

/-- A nonnegative capped type vector controls its cross term by the type squares. -/
theorem abs_type_cross_le {Kinds : Type v} [Fintype Kinds]
    (dy y : Kinds → ℝ) (b : ℝ) (hy : ∀ A, 0 ≤ y A) (hb : ∀ A, y A ≤ b) :
    |2 * (∑ A, dy A) * (∑ A, y A * dy A)| ≤
      2 * (Fintype.card Kinds : ℝ) * b * ∑ A, (dy A) ^ 2 := by
  have hpoint (A B : Kinds) : |2 * dy A * dy B| ≤ (dy A) ^ 2 + (dy B) ^ 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (dy A + dy B)]
    · nlinarith only [sq_nonneg (dy A - dy B)]
  have h := abs_cross_le_of_pointwise dy dy y (fun A => (dy A) ^ 2)
    (fun A => (dy A) ^ 2) hy hpoint
  have hsum : (∑ A, y A) ≤ (Fintype.card Kinds : ℝ) * b := by
    calc
      (∑ A, y A) ≤ ∑ _A : Kinds, b := Finset.sum_le_sum fun A _ => hb A
      _ = _ := by simp
  have hY : 0 ≤ ∑ A, (dy A) ^ 2 := Finset.sum_nonneg fun A _ => sq_nonneg _
  have hmass := mul_le_mul_of_nonneg_right hsum hY
  have htype := mul_le_mul_of_nonneg_left (weighted_sum_sq_le dy y b hb)
    (Nat.cast_nonneg (Fintype.card Kinds) : (0 : ℝ) ≤ _)
  nlinarith only [h, hmass, htype]

end TuranUniversality.StructuralThree.CurvatureFiniteSums
