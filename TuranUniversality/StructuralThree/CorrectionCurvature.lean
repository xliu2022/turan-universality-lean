module

public import TuranUniversality.StructuralThree.CorrectionBounds

@[expose] public section

/-! # Exact second variation and curvature bounds for module corrections

All expansions are identities for the actual finite module domains and root
fibers. The bounds allow signed directions and use only coordinate bounds
at the point, together with the actual root-fiber cardinalities.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

namespace ModuleData

variable {Kinds : Type v} [DecidableEq Kinds]

/-- The coefficient of the linear term in the actual quadratic correction. -/
noncomputable def polarization (M : ModuleData Kinds) (y h : Kinds → ℝ) : ℝ :=
  (∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A) -
    (∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, h A) -
    (∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, y A)

theorem correction_add_mul (M : ModuleData Kinds) (y h : Kinds → ℝ) (t : ℝ) :
    M.correction (fun A => y A + t * h A) =
      M.correction y + t * M.polarization y h + t ^ 2 * M.correction h := by
  have hsum (T : Finset Kinds) : (∑ A ∈ T, (y A + t * h A)) =
      (∑ A ∈ T, y A) + t * ∑ A ∈ T, h A := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsq : (∑ A ∈ M.leftTypes ∪ M.rightTypes, (y A + t * h A) ^ 2) =
      (∑ A ∈ M.leftTypes ∪ M.rightTypes, (y A) ^ 2) +
      2 * t * (∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A) +
      t ^ 2 * ∑ A ∈ M.leftTypes ∪ M.rightTypes, (h A) ^ 2 := by
    calc
      _ = ∑ A ∈ M.leftTypes ∪ M.rightTypes,
          ((y A) ^ 2 + 2 * t * (y A * h A) + t ^ 2 * (h A) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  unfold correction polarization
  rw [hsq, hsum M.leftTypes, hsum M.rightTypes]
  ring

variable [Fintype Kinds]

/-- A signed direction needs no positivity hypothesis for this quadratic bound. -/
theorem abs_correction_le_sum_sq (M : ModuleData Kinds) (h : Kinds → ℝ) :
    |M.correction h| ≤ ((Fintype.card Kinds : ℝ) + 1) * ∑ A, (h A) ^ 2 := by
  have hpart (T : Finset Kinds) : |∑ A ∈ T, h A| ≤ ∑ A, |h A| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun A _ _ => abs_nonneg (h A)))
  have hH : 0 ≤ ∑ A, |h A| := Finset.sum_nonneg fun A _ => abs_nonneg (h A)
  have hcross : |(∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, h A)| ≤
      (∑ A, |h A|) ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hpart M.leftTypes) (hpart M.rightTypes) (abs_nonneg _) hH
  have hcs : (∑ A, |h A|) ^ 2 ≤
      (Fintype.card Kinds : ℝ) * ∑ A, (h A) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Kinds)
        (fun _ => (1 : ℝ)) (fun A => |h A|)
  have hsub : (∑ A ∈ M.leftTypes ∪ M.rightTypes, (h A) ^ 2) ≤ ∑ A, (h A) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun A _ _ => sq_nonneg (h A))
  have hsum : 0 ≤ ∑ A, (h A) ^ 2 := Finset.sum_nonneg fun A _ => sq_nonneg (h A)
  calc
    |M.correction h| ≤ |(∑ A ∈ M.leftTypes ∪ M.rightTypes, (h A) ^ 2) / 2| +
        |(∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, h A)| := by
      simpa only [correction, sub_eq_add_neg, abs_neg] using
        abs_add_le ((∑ A ∈ M.leftTypes ∪ M.rightTypes, (h A) ^ 2) / 2)
          (-((∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, h A)))
    _ ≤ _ := by
      rw [abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun A _ => sq_nonneg (h A))
        (by norm_num))]
      nlinarith only [hcross, hcs, hsub, hsum]

/-- A box bound at the base point controls the actual polarization. -/
theorem abs_polarization_le (M : ModuleData Kinds) (y h : Kinds → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hy : ∀ A, 0 ≤ y A) (hyb : ∀ A, y A ≤ b) :
    |M.polarization y h| ≤ ((Fintype.card Kinds : ℝ) + 1) * b * ∑ A, |h A| := by
  have hmass (T : Finset Kinds) : |∑ A ∈ T, y A| ≤ (Fintype.card Kinds : ℝ) * b := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun A _ => hy A)]
    calc
      (∑ A ∈ T, y A) ≤ ∑ _A ∈ T, b := Finset.sum_le_sum fun A _ => hyb A
      _ = (T.card : ℝ) * b := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ T) hb
  have hdiag : |∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A| ≤
      b * ∑ A ∈ M.leftTypes ∪ M.rightTypes, |h A| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    rw [abs_mul, abs_of_nonneg (hy A)]
    exact mul_le_mul_of_nonneg_right (hyb A) (abs_nonneg _)
  have hleft : |(∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, h A)| ≤
      ((Fintype.card Kinds : ℝ) * b) * ∑ A ∈ M.rightTypes, |h A| := by
    rw [abs_mul]
    exact mul_le_mul (hmass M.leftTypes) (Finset.abs_sum_le_sum_abs _ _)
      (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)
  have hright : |(∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, y A)| ≤
      ((Fintype.card Kinds : ℝ) * b) * ∑ A ∈ M.leftTypes, |h A| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hmass M.rightTypes) (Finset.abs_sum_le_sum_abs _ _)
      (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hb)
  have hsub : (∑ A ∈ M.leftTypes ∪ M.rightTypes, |h A|) ≤ ∑ A, |h A| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun A _ _ => abs_nonneg (h A))
  have hunion := Finset.sum_union M.disjoint (f := fun A => |h A|)
  have hscale := mul_le_mul_of_nonneg_left hsub
    (show 0 ≤ ((Fintype.card Kinds : ℝ) + 1) * b by positivity)
  have htriangle : |M.polarization y h| ≤
      |∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A| +
      |(∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, h A)| +
      |(∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, y A)| := by
    unfold polarization
    simp only [sub_eq_add_neg]
    have h₁ := abs_add_le
      (∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A)
      (-((∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, h A)))
    have h₂ := abs_add_le
      ((∑ A ∈ M.leftTypes ∪ M.rightTypes, y A * h A) +
        -((∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, h A)))
      (-((∑ A ∈ M.leftTypes, h A) * (∑ A ∈ M.rightTypes, y A)))
    simp only [abs_neg] at h₁ h₂
    exact h₂.trans (add_le_add h₁ (le_refl _))
  nlinarith only [hdiag, hleft, hright, hscale, htriangle,
    congrArg (fun v : ℝ => b * v) hunion,
    congrArg (fun v : ℝ => ((Fintype.card Kinds : ℝ) * b) * v) hunion]

end ModuleData

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

omit [Fintype Modules] in
theorem moduleWeight_add_mul (S : ScalarData Roots Kinds Modules)
    (z dz : Roots → ℝ) (t : ℝ) (e : Modules) :
    S.moduleWeight (fun i => z i + t * dz i) e =
      S.moduleWeight z e + t * S.moduleWeight dz e := by
  unfold moduleWeight
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The genuine second derivative along a simultaneous root/type direction. -/
noncomputable def correctionSecondVariation (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) : ℝ :=
  ∑ e, (2 * S.moduleWeight z e * (S.modules e).correction dy +
    2 * S.moduleWeight dz e * (S.modules e).polarization y dy)

/-- The cubic odd terms cancel exactly in a symmetric second difference. -/
theorem correction_symmetric_difference (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    S.correction z y -
      (S.correction (fun i => z i + t * dz i) (fun A => y A + t * dy A) +
       S.correction (fun i => z i + (-t) * dz i) (fun A => y A + (-t) * dy A)) / 2 =
      -(t ^ 2) * S.correctionSecondVariation z y dz dy / 2 := by
  unfold correction correctionSecondVariation
  simp_rw [moduleWeight_add_mul, ModuleData.correction_add_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The midpoint deficit equals minus one eighth of the actual second variation
at the midpoint, in the endpoint-difference direction. -/
theorem correction_midpoint_identity (S : ScalarData Roots Kinds Modules)
    (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ) :
    S.correction (fun i => (z₀ i + z₁ i) / 2) (fun A => (y₀ A + y₁ A) / 2) -
      (S.correction z₀ y₀ + S.correction z₁ y₁) / 2 =
      -S.correctionSecondVariation
        (fun i => (z₀ i + z₁ i) / 2) (fun A => (y₀ A + y₁ A) / 2)
        (fun i => z₁ i - z₀ i) (fun A => y₁ A - y₀ A) / 8 := by
  have h := S.correction_symmetric_difference
    (fun i => (z₀ i + z₁ i) / 2) (fun A => (y₀ A + y₁ A) / 2)
    (fun i => z₁ i - z₀ i) (fun A => y₁ A - y₀ A) (1 / 2)
  have hz₁ : (fun i => (z₀ i + z₁ i) / 2 + (1 / 2) * (z₁ i - z₀ i)) = z₁ := by
    funext i; ring
  have hz₀ : (fun i => (z₀ i + z₁ i) / 2 + (-(1 / 2)) * (z₁ i - z₀ i)) = z₀ := by
    funext i; ring
  have hy₁ : (fun A => (y₀ A + y₁ A) / 2 + (1 / 2) * (y₁ A - y₀ A)) = y₁ := by
    funext A; ring
  have hy₀ : (fun A => (y₀ A + y₁ A) / 2 + (-(1 / 2)) * (y₁ A - y₀ A)) = y₀ := by
    funext A; ring
  rw [hz₁, hz₀, hy₁, hy₀] at h
  linarith

omit [Fintype Modules] in
/-- A bound on individual roots gives a bound on an actual module root fiber. -/
theorem moduleWeight_le_of_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (a : ℝ) (L : ℕ) (ha : 0 ≤ a)
    (hza : ∀ i, z i ≤ a) (e : Modules) (hL : (S.moduleRoots e).card ≤ L) :
    S.moduleWeight z e ≤ (L : ℝ) * a := by
  calc
    S.moduleWeight z e ≤ ∑ _i ∈ S.moduleRoots e, a :=
      Finset.sum_le_sum fun i _ => hza i
    _ = ((S.moduleRoots e).card : ℝ) * a := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hL) ha

variable [Fintype Kinds]

omit [Fintype Modules] in
/-- Young's inequality summed over actual root/type pairs. Both direction
vectors are arbitrary signed real vectors. -/
theorem moduleWeight_mul_sum_abs_le (S : ScalarData Roots Kinds Modules)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ) (e : Modules)
    (hL : (S.moduleRoots e).card ≤ L) :
    |S.moduleWeight dz e| * (∑ A, |dy A|) ≤
      ((L : ℝ) * (∑ A, (dy A) ^ 2) +
        (Fintype.card Kinds : ℝ) * (∑ i, (dz i) ^ 2)) / 2 := by
  have hterm (i : Roots) (A : Kinds) :
      2 * |dz i| * |dy A| ≤ (dz i) ^ 2 + (dy A) ^ 2 := by
    have h := sq_nonneg (|dz i| - |dy A|)
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith
  have hdouble :
      (∑ i ∈ S.moduleRoots e, ∑ A, 2 * |dz i| * |dy A|) ≤
      ∑ i ∈ S.moduleRoots e, ∑ A, ((dz i) ^ 2 + (dy A) ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun A _ => hterm i A
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at hdouble
  have habs : |S.moduleWeight dz e| ≤ ∑ i ∈ S.moduleRoots e, |dz i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hmul := mul_le_mul_of_nonneg_right habs
    (Finset.sum_nonneg (s := Finset.univ) fun A _ => abs_nonneg (dy A))
  have hY : 0 ≤ ∑ A, (dy A) ^ 2 := Finset.sum_nonneg fun A _ => sq_nonneg (dy A)
  have hcard : ((S.moduleRoots e).card : ℝ) * (∑ A, (dy A) ^ 2) ≤
      (L : ℝ) * (∑ A, (dy A) ^ 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hL) hY
  have hsub : (∑ i ∈ S.moduleRoots e, (dz i) ^ 2) ≤ ∑ i, (dz i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg (dz i))
  have hZ := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (Fintype.card Kinds) : (0 : ℝ) ≤ _)
  nlinarith only [hdouble, hmul, hcard, hZ]

/-- Explicit absolute curvature bound, uniform on a coordinate box. -/
theorem abs_correctionSecondVariation_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (a b : ℝ) (L : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a)
    (hy : ∀ A, 0 ≤ y A) (hyb : ∀ A, y A ≤ b)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    |S.correctionSecondVariation z y dz dy| ≤
      2 * (Fintype.card Modules : ℝ) * L * a * ((Fintype.card Kinds : ℝ) + 1) *
          (∑ A, (dy A) ^ 2) +
        (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) * b *
          ((L : ℝ) * (∑ A, (dy A) ^ 2) +
            (Fintype.card Kinds : ℝ) * (∑ i, (dz i) ^ 2)) := by
  let Y : ℝ := ∑ A, (dy A) ^ 2
  let Z : ℝ := ∑ i, (dz i) ^ 2
  let H : ℝ := ∑ A, |dy A|
  let m : ℝ := Fintype.card Kinds
  have hY : 0 ≤ Y := Finset.sum_nonneg fun A _ => sq_nonneg (dy A)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hlocal (e : Modules) :
      |2 * S.moduleWeight z e * (S.modules e).correction dy +
        2 * S.moduleWeight dz e * (S.modules e).polarization y dy| ≤
      2 * (L : ℝ) * a * (m + 1) * Y +
        (m + 1) * b * ((L : ℝ) * Y + m * Z) := by
    have hweight := S.moduleWeight_nonneg z hz e
    have hweightBound := S.moduleWeight_le_of_le z a L ha hza e (hL e)
    have hR := (S.modules e).abs_correction_le_sum_sq dy
    have hRmul : S.moduleWeight z e * |(S.modules e).correction dy| ≤
        ((L : ℝ) * a) * ((m + 1) * Y) :=
      mul_le_mul hweightBound hR (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ha)
    have hP := (S.modules e).abs_polarization_le y dy b hb hy hyb
    have hPmul := mul_le_mul_of_nonneg_left hP
      (abs_nonneg (S.moduleWeight dz e))
    have hYoung := mul_le_mul_of_nonneg_left
      (S.moduleWeight_mul_sum_abs_le dz dy L e (hL e))
      (show 0 ≤ 2 * (m + 1) * b by positivity)
    have htriangle := abs_add_le
      (2 * S.moduleWeight z e * (S.modules e).correction dy)
      (2 * S.moduleWeight dz e * (S.modules e).polarization y dy)
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_nonneg hweight] at htriangle
    change |(S.modules e).polarization y dy| ≤ (m + 1) * b * H at hP
    change |S.moduleWeight dz e| * |(S.modules e).polarization y dy| ≤
      |S.moduleWeight dz e| * ((m + 1) * b * H) at hPmul
    change 2 * (m + 1) * b * (|S.moduleWeight dz e| * H) ≤
      2 * (m + 1) * b * (((L : ℝ) * Y + m * Z) / 2) at hYoung
    nlinarith only [hRmul, hPmul, hYoung, htriangle]
  calc
    |S.correctionSecondVariation z y dz dy| ≤
        ∑ e, |2 * S.moduleWeight z e * (S.modules e).correction dy +
          2 * S.moduleWeight dz e * (S.modules e).polarization y dy| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Modules, (2 * (L : ℝ) * a * (m + 1) * Y +
        (m + 1) * b * ((L : ℝ) * Y + m * Z)) :=
      Finset.sum_le_sum fun e _ => hlocal e
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [Y, Z, m]
      ring

/-- The one-sided version used to dominate the correction by base curvature. -/
theorem correctionSecondVariation_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (a b : ℝ) (L : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a)
    (hy : ∀ A, 0 ≤ y A) (hyb : ∀ A, y A ≤ b)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    S.correctionSecondVariation z y dz dy ≤
      2 * (Fintype.card Modules : ℝ) * L * a * ((Fintype.card Kinds : ℝ) + 1) *
          (∑ A, (dy A) ^ 2) +
        (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) * b *
          ((L : ℝ) * (∑ A, (dy A) ^ 2) +
            (Fintype.card Kinds : ℝ) * (∑ i, (dz i) ^ 2)) :=
  (le_abs_self _).trans (S.abs_correctionSecondVariation_le z y dz dy a b L ha hb hz hza hy hyb hL)

end ScalarData

end TuranUniversality.StructuralThree
