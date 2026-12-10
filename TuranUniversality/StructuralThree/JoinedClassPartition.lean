module

public import TuranUniversality.StructuralThree.ClassSamplingBounds

@[expose] public section

/-! # Adjoining the unchanged payload as one distinguished class -/

noncomputable section

namespace TuranUniversality.StructuralThree.JoinedClassPartition

open scoped BigOperators Classical
open ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]

def join (U : Finset V) (c : V → J) (v : V) : Option J :=
  if v ∈ U then none else some (c v)

omit [DecidableEq J] in
theorem sum_mem (U : Finset V) (f : V → ℝ) :
    (∑ v, if v ∈ U then f v else 0) = ∑ v ∈ U, f v := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

omit [DecidableEq J] in
theorem sum_not_mem (U : Finset V) (f : V → ℝ) :
    (∑ v, if v ∉ U then f v else 0) = ∑ v ∈ Finset.univ \ U, f v := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp

omit [Fintype V] [DecidableEq J] in
@[simp] theorem join_eq_none (U : Finset V) (c : V → J) (v : V) :
    join U c v = none ↔ v ∈ U := by
  by_cases hv : v ∈ U <;> simp [join, hv]

theorem payload_mass (U : Finset V) (c : V → J) (x : V → ℝ) :
    IndependentVectorSampling.mass (cell (join U c) x none) = ∑ v ∈ U, x v := by
  simp only [IndependentVectorSampling.mass, cell, join_eq_none]
  exact sum_mem U x

def crossError (A : V → V → Prop) (c : V → J) (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if c a ≠ c b ∧ ¬ A a b then x a * x b else 0

def exteriorCrossError (A : V → V → Prop) (U : Finset V) (c : V → J) (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if a ∉ U ∧ b ∉ U ∧ c a ≠ c b ∧ ¬ A a b then x a * x b else 0

def boundaryError (A : V → V → Prop) (U : Finset V) (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if a ∈ U ∧ b ∉ U ∧ ¬ A a b then x a * x b else 0

def exteriorKernel (U : Finset V) (c : V → J) (K : V → V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, if a ∉ U ∧ b ∉ U ∧ c a = c b then x a * K a b * x b else 0

theorem boundaryError_nonneg (A : V → V → Prop) (U : Finset V)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) : 0 ≤ boundaryError A U x := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact mul_nonneg (hx a) (hx b)
  · exact le_rfl

theorem crossError_join (A : V → V → Prop) (hA : ∀ a b, A a b ↔ A b a)
    (U : Finset V) (c : V → J) (x : V → ℝ) :
    crossError A (join U c) x = exteriorCrossError A U c x + 2 * boundaryError A U x := by
  have he (a b : V) :
      (if join U c a ≠ join U c b ∧ ¬ A a b then x a * x b else 0) =
      (if a ∉ U ∧ b ∉ U ∧ c a ≠ c b ∧ ¬ A a b then x a * x b else 0) +
      (if a ∈ U ∧ b ∉ U ∧ ¬ A a b then x a * x b else 0) +
      (if b ∈ U ∧ a ∉ U ∧ ¬ A b a then x b * x a else 0) := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      by_cases hab : A a b <;> simp [join, ha, hb, hab, ← hA a b, mul_comm]
  unfold crossError exteriorCrossError boundaryError
  simp_rw [he, Finset.sum_add_distrib]
  have hs : (∑ a : V, ∑ b : V, if b ∈ U ∧ a ∉ U ∧ ¬ A b a then x b * x a else 0) =
      ∑ a : V, ∑ b : V, if a ∈ U ∧ b ∉ U ∧ ¬ A a b then x a * x b else 0 :=
    Finset.sum_comm
  rw [hs]
  ring

theorem withinQuadratic_join (U : Finset V) (c : V → J) (K : V → V → ℝ)
    (hU : ∀ a ∈ U, ∀ b ∈ U, K a b = 0) (x : V → ℝ) :
    withinQuadratic (join U c) K x = (1 / 2 : ℝ) * exteriorKernel U c K x := by
  unfold withinQuadratic exteriorKernel
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U
    · simp [join, ha, hb, hU a ha b hb]
    · simp [join, ha, hb]
  · by_cases hb : b ∈ U
    · simp [join, ha, hb]
    · simp [join, ha, hb]

theorem exteriorCrossError_eq (A : V → V → Prop) (U : Finset V) (c : V → J) (x : V → ℝ) :
    exteriorCrossError A U c x = ∑ a ∈ Finset.univ \ U, ∑ b ∈ Finset.univ \ U,
      if c a ≠ c b ∧ ¬ A a b then x a * x b else 0 := by
  unfold exteriorCrossError
  rw [← sum_not_mem U]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ U
  · simp [ha]
  · simp only [ha, not_false_eq_true, true_and, ite_true]
    rw [← sum_not_mem U]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ U <;> simp [hb]

theorem boundaryError_eq (A : V → V → Prop) (U : Finset V) (x : V → ℝ) :
    boundaryError A U x = ∑ a ∈ U, x a * ∑ b ∈ Finset.univ \ U, if ¬ A a b then x b else 0 := by
  have hmask : (∑ a ∈ U, x a * ∑ b ∈ Finset.univ \ U, if ¬ A a b then x b else 0) =
      ∑ a, if a ∈ U then x a * ∑ b ∈ Finset.univ \ U, if ¬ A a b then x b else 0 else 0 := by
    exact (sum_mem U _).symm
  rw [hmask]
  unfold boundaryError
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ U
  · simp only [ha, true_and, ite_true]
    rw [← sum_not_mem U, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ U <;> by_cases hab : A a b <;> simp [hb, hab]
  · simp [ha]

theorem exteriorKernel_eq (U : Finset V) (c : V → J) (K : V → V → ℝ) (x : V → ℝ) :
    exteriorKernel U c K x = ∑ a ∈ Finset.univ \ U, ∑ b ∈ Finset.univ \ U,
      if c a = c b then x a * K a b * x b else 0 := by
  unfold exteriorKernel
  rw [← sum_not_mem U]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ U
  · simp [ha]
  · simp only [ha, not_false_eq_true, true_and, ite_true]
    rw [← sum_not_mem U]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ U <;> simp [hb]

end TuranUniversality.StructuralThree.JoinedClassPartition
