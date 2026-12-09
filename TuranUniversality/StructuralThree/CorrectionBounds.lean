module

public import TuranUniversality.StructuralThree.TypedData
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Effective bounds for the actual module correction

The correction bounds use the actual finite domain-type sets and indexed root
fibers. Root-coordinate errors are controlled by their actual sum of squared
deviations. No optimization or anticipated bound is part of the input data.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

namespace ModuleData

variable {Kinds : Type v} [Fintype Kinds] [DecidableEq Kinds]

/-- Dropping the nonnegative cross-side term gives the exact global-square bound. -/
theorem correction_le_half_sum_sq (M : ModuleData Kinds) (y : Kinds → ℝ)
    (hy : ∀ A, 0 ≤ y A) : M.correction y ≤ (∑ A, (y A) ^ 2) / 2 := by
  have hsub : (∑ A ∈ M.leftTypes ∪ M.rightTypes, (y A) ^ 2) ≤ ∑ A, (y A) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun A _ _ => sq_nonneg (y A))
  have hcross := mul_nonneg (Finset.sum_nonneg (s := M.leftTypes) fun A _ => hy A)
    (Finset.sum_nonneg (s := M.rightTypes) fun A _ => hy A)
  unfold correction
  linarith

/-- A uniform signed bound on the module correction at nonnegative type weights. -/
theorem abs_correction_le_half_typeMass_sq (M : ModuleData Kinds) (y : Kinds → ℝ)
    (hy : ∀ A, 0 ≤ y A) : |M.correction y| ≤ (typeMass y) ^ 2 / 2 := by
  have hleft : 0 ≤ ∑ A ∈ M.leftTypes, y A := Finset.sum_nonneg fun A _ => hy A
  have hright : 0 ≤ ∑ A ∈ M.rightTypes, y A := Finset.sum_nonneg fun A _ => hy A
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hsides : (∑ A ∈ M.leftTypes, y A) + (∑ A ∈ M.rightTypes, y A) ≤ typeMass y := by
    rw [← Finset.sum_union M.disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun A _ _ => hy A)
  have hsideSquares : ((∑ A ∈ M.leftTypes, y A) + (∑ A ∈ M.rightTypes, y A)) ^ 2 ≤
      (typeMass y) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsides) (add_nonneg hv (add_nonneg hleft hright))]
  have hsumSquares : (∑ A, (y A) ^ 2) ≤ (typeMass y) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun A _ => hy A)
  have hdomainSquares : 0 ≤ ∑ A ∈ M.leftTypes ∪ M.rightTypes, (y A) ^ 2 :=
    Finset.sum_nonneg fun A _ => sq_nonneg (y A)
  have hupper := M.correction_le_half_sum_sq y hy
  apply abs_le.mpr
  constructor
  · unfold correction
    nlinarith [sq_nonneg (∑ A ∈ M.leftTypes, y A), sq_nonneg (∑ A ∈ M.rightTypes, y A)]
  · linarith

theorem abs_correction_le_typeMass_sq (M : ModuleData Kinds) (y : Kinds → ℝ)
    (hy : ∀ A, 0 ≤ y A) : |M.correction y| ≤ (typeMass y) ^ 2 := by
  have h := M.abs_correction_le_half_typeMass_sq y hy
  nlinarith [sq_nonneg (typeMass y)]

end ModuleData

section RootCoordinates

variable {Roots : Type u} [Fintype Roots] [DecidableEq Roots]

theorem rootVariance_univ_nonneg (z : Roots → ℝ) : 0 ≤ rootVariance Finset.univ z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem root_coordinate_sq_deviation_le (z : Roots → ℝ) (i : Roots) :
    (z i - rootMass z / (Fintype.card Roots : ℝ)) ^ 2 ≤ rootVariance Finset.univ z := by
  simpa only [rootVariance, rootMass, Finset.card_univ] using
    Finset.single_le_sum
      (f := fun j => (z j - rootMass z / (Fintype.card Roots : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem root_coordinate_abs_deviation_le_sqrt (z : Roots → ℝ) (i : Roots) :
    |z i - rootMass z / (Fintype.card Roots : ℝ)| ≤ Real.sqrt (rootVariance Finset.univ z) :=
  Real.abs_le_sqrt (root_coordinate_sq_deviation_le z i)

theorem root_coordinate_le_mean_add_sqrt (z : Roots → ℝ) (i : Roots) :
    z i ≤ rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z) := by
  have h := (abs_le.mp (root_coordinate_abs_deviation_le_sqrt z i)).2
  linarith

end RootCoordinates

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

omit [Fintype Modules] in
theorem moduleWeight_nonneg (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) (e : Modules) : 0 ≤ S.moduleWeight z e :=
  Finset.sum_nonneg fun i _ => hz i

/-- The indexed fibers are disjoint and omit only the unindexed root block. -/
theorem sum_moduleWeight_le_rootMass (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) : (∑ e, S.moduleWeight z e) ≤ rootMass z := by
  have hsum := S.sum_moduleWeight z (fun _ => 1)
  simp only [mul_one] at hsum
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  cases S.rootBlock i <;> simp [hz i]

omit [Fintype Modules] in
/-- Every root in the actual module fiber satisfies the same variance bound. -/
theorem moduleWeight_le_mean_add_sqrt (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (L : ℕ) (hz : ∀ i, 0 ≤ z i) (e : Modules)
    (hL : (S.moduleRoots e).card ≤ L) :
    S.moduleWeight z e ≤ (L : ℝ) *
      (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) := by
  have hmean : 0 ≤ rootMass z / (Fintype.card Roots : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => hz i) (Nat.cast_nonneg _)
  calc
    S.moduleWeight z e ≤ ∑ _i ∈ S.moduleRoots e,
        (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) :=
      Finset.sum_le_sum fun i _ => root_coordinate_le_mean_add_sqrt z i
    _ = ((S.moduleRoots e).card : ℝ) *
        (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hL)
      (add_nonneg hmean (Real.sqrt_nonneg _))

variable [Fintype Kinds]

theorem correction_le_rootMass_half_sum_sq (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A) :
    S.correction z y ≤ rootMass z / 2 * ∑ A, (y A) ^ 2 := by
  calc
    S.correction z y ≤ ∑ e, S.moduleWeight z e * ((∑ A, (y A) ^ 2) / 2) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        ((S.modules e).correction_le_half_sum_sq y hy) (S.moduleWeight_nonneg z hz e)
    _ = (∑ e, S.moduleWeight z e) * ((∑ A, (y A) ^ 2) / 2) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ rootMass z * ((∑ A, (y A) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right (S.sum_moduleWeight_le_rootMass z hz)
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The type baseline plus all actual module corrections has the coarse budget. -/
theorem type_main_add_correction_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A) :
    rootMass z * elementary Finset.univ y 2 + S.correction z y ≤
      rootMass z * (typeMass y) ^ 2 / 2 := by
  have he := elementary_second_identity (Finset.univ : Finset Kinds) y
  change 2 * elementary Finset.univ y 2 = (typeMass y) ^ 2 - ∑ A, (y A) ^ 2 at he
  have he' := congrArg (fun a : ℝ => rootMass z * a) he
  have h := S.correction_le_rootMass_half_sum_sq z y hz hy
  nlinarith only [he', h]

/-- The absolute correction is controlled by the total indexed root mass. -/
theorem abs_correction_le_sum_moduleWeight (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A) :
    |S.correction z y| ≤ (∑ e, S.moduleWeight z e) * (typeMass y) ^ 2 := by
  calc
    |S.correction z y| ≤ ∑ e, |S.moduleWeight z e * (S.modules e).correction y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, S.moduleWeight z e * (typeMass y) ^ 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul, abs_of_nonneg (S.moduleWeight_nonneg z hz e)]
      exact mul_le_mul_of_nonneg_left ((S.modules e).abs_correction_le_typeMass_sq y hy)
        (S.moduleWeight_nonneg z hz e)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Effective fine bound from the actual block cardinalities and root variance. -/
theorem abs_correction_le (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (L : ℕ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    |S.correction z y| ≤ (Fintype.card Modules : ℝ) * L *
      (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) *
        (typeMass y) ^ 2 := by
  have hsum : (∑ e, S.moduleWeight z e) ≤ (Fintype.card Modules : ℝ) * L *
      (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) := by
    calc
      (∑ e, S.moduleWeight z e) ≤ ∑ _e : Modules, (L : ℝ) *
          (rootMass z / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) :=
        Finset.sum_le_sum fun e _ => S.moduleWeight_le_mean_add_sqrt z L hz e (hL e)
      _ = _ := by simp [mul_assoc]
  exact (S.abs_correction_le_sum_moduleWeight z y hz hy).trans
    (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))

theorem abs_correction_le_of_rootMass_le_one (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (L : ℕ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) (hs : rootMass z ≤ 1) :
    |S.correction z y| ≤ (Fintype.card Modules : ℝ) * L *
      (1 / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) *
        (typeMass y) ^ 2 := by
  apply (S.abs_correction_le z y L hz hy hL).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hdiv : rootMass z / (Fintype.card Roots : ℝ) ≤ 1 / (Fintype.card Roots : ℝ) :=
    div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
  linarith

end ScalarData

/-- Young absorption for the actual square-root variance term. The coefficient
and type-mass variable may be arbitrary real numbers. -/
theorem young_sqrt_variance (C V v c : ℝ) (hV : 0 ≤ V) (hc : 0 < c) :
    C * Real.sqrt V * v ^ 2 ≤ c * V + C ^ 2 / (4 * c) * v ^ 4 := by
  have hscaled := congrArg (fun a : ℝ => 4 * c ^ 2 * a) (Real.sq_sqrt hV)
  have hnum : (C * Real.sqrt V * v ^ 2 - c * V) * (4 * c) ≤ C ^ 2 * v ^ 4 := by
    nlinarith only [sq_nonneg (2 * c * Real.sqrt V - C * v ^ 2), hscaled]
  have hdiv := (le_div_iff₀ (show 0 < 4 * c by positivity)).mpr hnum
  have hid : C ^ 2 * v ^ 4 / (4 * c) = C ^ 2 / (4 * c) * v ^ 4 := by ring
  rw [hid] at hdiv
  linarith

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- A form ready to absorb the correction into a negative variance penalty. -/
theorem abs_correction_le_young (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (L : ℕ) (c : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) (hs : rootMass z ≤ 1) (hc : 0 < c) :
    |S.correction z y| ≤
      ((Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) * (typeMass y) ^ 2 +
        c * rootVariance Finset.univ z +
          ((Fintype.card Modules : ℝ) * L) ^ 2 / (4 * c) * (typeMass y) ^ 4 := by
  have h := S.abs_correction_le_of_rootMass_le_one z y L hz hy hL hs
  have hY := young_sqrt_variance ((Fintype.card Modules : ℝ) * L)
    (rootVariance Finset.univ z) (typeMass y) c (rootVariance_univ_nonneg z) hc
  calc
    |S.correction z y| ≤ (Fintype.card Modules : ℝ) * L *
        (1 / (Fintype.card Roots : ℝ) + Real.sqrt (rootVariance Finset.univ z)) *
          (typeMass y) ^ 2 := h
    _ = ((Fintype.card Modules : ℝ) * L) / (Fintype.card Roots : ℝ) * (typeMass y) ^ 2 +
        ((Fintype.card Modules : ℝ) * L) * Real.sqrt (rootVariance Finset.univ z) *
          (typeMass y) ^ 2 := by ring
    _ ≤ _ := by linarith

end ScalarData

end TuranUniversality.StructuralThree
