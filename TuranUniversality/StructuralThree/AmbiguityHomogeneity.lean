module

public import TuranUniversality.StructuralThree.AmbiguityEnvelope

@[expose] public section

/-! # Exact scaling of the actual ambiguity envelope

The root and type terms are homogeneous finite sums. Both entries of the
ambiguity cap scale by the same nonnegative square, so its scaling formula
also holds for every real scale, without differentiating the minimum.
-/

namespace TuranUniversality.StructuralThree.AmbiguityHomogeneity

open scoped BigOperators
open Weighted

universe u v w

theorem elementary_scale {V : Type u} [DecidableEq V]
    (I : Finset V) (x : V → ℝ) (c : ℝ) (k : ℕ) :
    elementary I (fun i => c * x i) k = c ^ k * elementary I x k := by
  unfold elementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Finset.prod_mul_distrib, Finset.prod_const,
    (Finset.mem_powersetCard.mp he).2]

theorem rootMass_scale {V : Type u} [Fintype V] (x : V → ℝ) (c : ℝ) :
    rootMass (fun i => c * x i) = c * rootMass x := by
  simp only [rootMass, Finset.mul_sum]

theorem typeMass_scale {V : Type u} [Fintype V] (x : V → ℝ) (c : ℝ) :
    typeMass (fun i => c * x i) = c * typeMass x := by
  simp only [typeMass, Finset.mul_sum]

theorem rootVariance_scale {V : Type u} [DecidableEq V]
    (I : Finset V) (x : V → ℝ) (c : ℝ) :
    rootVariance I (fun i => c * x i) = c ^ 2 * rootVariance I x := by
  unfold rootVariance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  ring

theorem moduleCorrection_scale {Kinds : Type v} [DecidableEq Kinds]
    (M : ModuleData Kinds) (y : Kinds → ℝ) (c : ℝ) :
    M.correction (fun A => c * y A) = c ^ 2 * M.correction y := by
  simp only [ModuleData.correction, mul_pow, ← Finset.mul_sum]
  ring

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds]

omit [DecidableEq Kinds] in
theorem codeCoefficient_scale (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (A : Kinds) (c : ℝ) :
    codeCoefficient C (fun i => c * z i) A = c ^ 2 * codeCoefficient C z A := by
  unfold codeCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hcard]

theorem ambiguityCap_scale (z : Roots → ℝ) (c : ℝ) :
    ambiguityCap (fun i => c * z i) = c ^ 2 * ambiguityCap z := by
  unfold ambiguityCap
  rw [rootMass_scale, rootVariance_scale, mul_min_of_nonneg _ _ (sq_nonneg c)]
  congr 1 <;> ring

variable [DecidableEq Modules]

theorem moduleWeight_scale (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (e : Modules) (c : ℝ) :
    S.moduleWeight (fun i => c * z i) e = c * S.moduleWeight z e := by
  simp only [ScalarData.moduleWeight, Finset.mul_sum]

variable [Fintype Modules]

theorem correction_scale (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (c : ℝ) :
    S.correction (fun i => c * z i) (fun A => c * y A) = c ^ 3 * S.correction z y := by
  unfold ScalarData.correction
  simp_rw [moduleWeight_scale, moduleCorrection_scale]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

variable [Fintype Kinds]

theorem phi_scale (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (c : ℝ) :
    S.phi (fun i => c * z i) (fun A => c * y A) = c ^ 3 * S.phi z y := by
  unfold ScalarData.phi
  simp_rw [elementary_scale, codeCoefficient_scale, rootMass_scale, correction_scale]
  have hcode : (∑ A, c ^ 2 * codeCoefficient S.codes z A * (c * y A)) =
      c ^ 3 * ∑ A, codeCoefficient S.codes z A * y A := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    ring
  rw [hcode]
  ring

theorem cappedPhi_scale (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (a c : ℝ) :
    S.cappedPhi (fun i => c * z i) (fun A => c * y A) (c * a) =
      c ^ 3 * S.cappedPhi z y a := by
  unfold ScalarData.cappedPhi
  rw [phi_scale, ambiguityCap_scale, rootMass_scale, typeMass_scale]
  ring

end TuranUniversality.StructuralThree.AmbiguityHomogeneity
