module

public import TuranUniversality.StructuralThree.CorrectionBounds

@[expose] public section

/-!
# Coordinate bounds from the actual joint localization error

The input is one joint error bound involving the actual root and type variances.
It yields separate loss, variance, and mass bounds, followed by pointwise bounds
at the target root and type weights. The score comparison supplying the joint
error is kept separate from these finite-dimensional consequences.
-/

namespace TuranUniversality.StructuralThree.LocalizationCoordinates

open scoped BigOperators
open Weighted

universe u v

private theorem sq_distance_le (a b c : ℝ) :
    (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by
  nlinarith only [sq_nonneg (a - 2 * b + c)]

/-- The change from a mean of total mass `1 - t` to the target mean `1`
is smaller than the root-count-cubed scale. -/
theorem mean_shift_sq_le (q H t : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t)
    (hbound : t ≤ H / q) : (t / q) ^ 2 ≤ H ^ 2 / q ^ 3 := by
  have hqpos : 0 < q := by linarith
  have hqzero : q ≠ 0 := ne_of_gt hqpos
  have htq : t * q ≤ H := (le_div_iff₀ hqpos).mp hbound
  have htqnonneg : 0 ≤ t * q := mul_nonneg ht hqpos.le
  have hH : 0 ≤ H := htqnonneg.trans htq
  have hsquare : (t * q) ^ 2 ≤ H ^ 2 := (sq_le_sq₀ htqnonneg hH).mpr htq
  have hqq : q ≤ q ^ 2 := by nlinarith only [hq]
  have hscaled := mul_le_mul_of_nonneg_left hqq (sq_nonneg t)
  apply (le_div_iff₀ (pow_pos hqpos 3)).mpr
  have hid : (t / q) ^ 2 * q ^ 3 = t ^ 2 * q := by field_simp
  rw [hid]
  nlinarith only [hscaled, hsquare]

/-- An explicit root-count threshold turns the square error into a strict margin. -/
theorem strict_margin_of_sq (q x a B : ℝ) (hq : 0 < q)
    (hbound : (x - a) ^ 2 ≤ B / q ^ 3) (hsize : 256 * B < q) :
    a - 1 / (16 * q) < x ∧ x < a + 1 / (16 * q) := by
  have hqzero := ne_of_gt hq
  have hsmall : B / q ^ 3 < (1 / (16 * q)) ^ 2 := by
    apply (div_lt_iff₀ (pow_pos hq 3)).mpr
    have hid : (1 / (16 * q)) ^ 2 * q ^ 3 = q / 256 := by field_simp; norm_num
    rw [hid]
    linarith
  have h := abs_lt_of_sq_lt_sq' (hbound.trans_lt hsmall)
    (show 0 ≤ 1 / (16 * q) by positivity)
  constructor <;> linarith

variable {Roots : Type u} {Kinds : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]

local notation "q" => (Fintype.card Roots : ℝ)
local notation "m" => (Fintype.card Kinds : ℝ)

/-- Each nonnegative component inherits its own explicit error budget. -/
theorem joint_error_bounds (z : Roots → ℝ) (y : Kinds → ℝ) (Q K : ℝ)
    (hm : 0 < Fintype.card Kinds) (hQ : 0 ≤ Q)
    (herror : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) +
      (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q ≤ K / q ^ 3) :
    Q ≤ K / q ^ 3 ∧
      rootVariance Finset.univ z ≤ 32 * K / q ^ 3 ∧
      rootVariance Finset.univ y ≤ 32 * K / q ^ 3 ∧
      (typeMass y - m / (2 * q)) ^ 2 ≤ 2 * m * K / q ^ 3 := by
  have hmpos : 0 < m := by exact_mod_cast hm
  have hV := rootVariance_univ_nonneg z
  have hW := rootVariance_univ_nonneg y
  have hmass : 0 ≤ (typeMass y - m / (2 * q)) ^ 2 / (2 * m) := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h : rootVariance Finset.univ z ≤ 32 * (K / q ^ 3) := by linarith
    convert h using 1; ring
  · have h : rootVariance Finset.univ y ≤ 32 * (K / q ^ 3) := by linarith
    convert h using 1; ring
  · have hpart : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) ≤ K / q ^ 3 := by
      linarith
    have hclear := (div_le_iff₀ (show 0 < 2 * m by positivity)).mp hpart
    convert hclear using 1; ring

/-- Pointwise root control includes the displacement of the root mean. -/
theorem root_pointwise_sq (z : Roots → ℝ) (y : Kinds → ℝ) (w Q H K : ℝ)
    (hq : 0 < Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (ht : typeMass y + w ≤ H / q)
    (herror : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) +
      (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q ≤ K / q ^ 3)
    (i : Roots) : (z i - 1 / q) ^ 2 ≤ (64 * K + 2 * H ^ 2) / q ^ 3 := by
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ Fintype.card Roots from hq)
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hs : rootMass z = 1 - (typeMass y + w) := by linarith
  have hshift : (rootMass z / q - 1 / q) ^ 2 ≤ H ^ 2 / q ^ 3 := by
    calc
      (rootMass z / q - 1 / q) ^ 2 = ((typeMass y + w) / q) ^ 2 := by rw [hs]; ring
      _ ≤ _ := mean_shift_sq_le q H (typeMass y + w) hqone (add_nonneg hv hw) ht
  have hV := (joint_error_bounds z y Q K hm hQ herror).2.1
  have hi := (root_coordinate_sq_deviation_le z i).trans hV
  calc
    (z i - 1 / q) ^ 2 ≤ 2 * (z i - rootMass z / q) ^ 2 +
        2 * (rootMass z / q - 1 / q) ^ 2 := sq_distance_le _ _ _
    _ ≤ 2 * (32 * K / q ^ 3) + 2 * (H ^ 2 / q ^ 3) := by linarith
    _ = _ := by ring

/-- Pointwise type control includes the displacement of the type mean. -/
theorem type_pointwise_sq (z : Roots → ℝ) (y : Kinds → ℝ) (Q K : ℝ)
    (hq : 0 < Fintype.card Roots) (hm : 0 < Fintype.card Kinds) (hQ : 0 ≤ Q)
    (herror : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) +
      (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q ≤ K / q ^ 3)
    (A : Kinds) : (y A - 1 / (2 * q)) ^ 2 ≤ (64 * K + 4 * K / m) / q ^ 3 := by
  have hqpos : 0 < q := by exact_mod_cast hq
  have hmpos : 0 < m := by exact_mod_cast hm
  have hqzero := ne_of_gt hqpos
  have hmzero := ne_of_gt hmpos
  obtain ⟨_, _, hW, hmass⟩ := joint_error_bounds z y Q K hm hQ herror
  have hscaled := div_le_div_of_nonneg_right hmass (sq_nonneg m)
  have hshift : (typeMass y / m - 1 / (2 * q)) ^ 2 ≤ (2 * K / m) / q ^ 3 := by
    convert hscaled using 1 <;> field_simp
  have hi : (y A - typeMass y / m) ^ 2 ≤ 32 * K / q ^ 3 := by
    exact (root_coordinate_sq_deviation_le y A).trans hW
  calc
    (y A - 1 / (2 * q)) ^ 2 ≤ 2 * (y A - typeMass y / m) ^ 2 +
        2 * (typeMass y / m - 1 / (2 * q)) ^ 2 := sq_distance_le _ _ _
    _ ≤ 2 * (32 * K / q ^ 3) + 2 * ((2 * K / m) / q ^ 3) := by linarith
    _ = _ := by ring

/-- Both families of actual coordinates satisfy their explicit square bounds. -/
theorem pointwise_sq_bounds (z : Roots → ℝ) (y : Kinds → ℝ) (w Q H K : ℝ)
    (hq : 0 < Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (ht : typeMass y + w ≤ H / q)
    (herror : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) +
      (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q ≤ K / q ^ 3) :
    (∀ i, (z i - 1 / q) ^ 2 ≤ (64 * K + 2 * H ^ 2) / q ^ 3) ∧
      ∀ A, (y A - 1 / (2 * q)) ^ 2 ≤ (64 * K + 4 * K / m) / q ^ 3 :=
  ⟨root_pointwise_sq z y w Q H K hq hm hy hw hQ hmass ht herror,
    type_pointwise_sq z y Q K hq hm hQ herror⟩

/-- Under explicit thresholds the actual coordinates lie strictly inside their
root and type windows. In particular every coordinate is positive. -/
theorem pointwise_strict_margins (z : Roots → ℝ) (y : Kinds → ℝ) (w Q H K : ℝ)
    (hq : 0 < Fintype.card Roots) (hm : 0 < Fintype.card Kinds)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (ht : typeMass y + w ≤ H / q)
    (herror : (typeMass y - m / (2 * q)) ^ 2 / (2 * m) +
      (rootVariance Finset.univ z + rootVariance Finset.univ y) / 32 + Q ≤ K / q ^ 3)
    (hrootSize : 256 * (64 * K + 2 * H ^ 2) < q)
    (htypeSize : 256 * (64 * K + 4 * K / m) < q) :
    (∀ i, 15 / (16 * q) < z i ∧ z i < 17 / (16 * q)) ∧
      ∀ A, 7 / (16 * q) < y A ∧ y A < 9 / (16 * q) := by
  have hqpos : 0 < q := by exact_mod_cast hq
  have hqzero := ne_of_gt hqpos
  obtain ⟨hzsq, hysq⟩ := pointwise_sq_bounds z y w Q H K hq hm hy hw hQ hmass ht herror
  constructor
  · intro i
    have h := strict_margin_of_sq q (z i) (1 / q) (64 * K + 2 * H ^ 2)
      hqpos (hzsq i) hrootSize
    have hlo : 1 / q - 1 / (16 * q) = 15 / (16 * q) := by field_simp; norm_num
    have hhi : 1 / q + 1 / (16 * q) = 17 / (16 * q) := by field_simp; norm_num
    simpa only [hlo, hhi] using h
  · intro A
    have h := strict_margin_of_sq q (y A) (1 / (2 * q)) (64 * K + 4 * K / m)
      hqpos (hysq A) htypeSize
    have hlo : 1 / (2 * q) - 1 / (16 * q) = 7 / (16 * q) := by field_simp; norm_num
    have hhi : 1 / (2 * q) + 1 / (16 * q) = 9 / (16 * q) := by field_simp; norm_num
    simpa only [hlo, hhi] using h

end TuranUniversality.StructuralThree.LocalizationCoordinates
