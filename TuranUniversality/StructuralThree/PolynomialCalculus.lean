module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-! # Rational polynomials, actual derivatives, and nondegenerate stationary points

These bridges connect the formal partial derivatives of a rational polynomial
to ordinary real derivatives on affine lines. Strictly negative line curvature
then proves that the evaluated Hessian has nonzero determinant.
-/

namespace TuranUniversality.StructuralThree.PolynomialCalculus

open scoped BigOperators Topology
open MvPolynomial Matrix

universe u
variable {I : Type u}

noncomputable def line (x d : I → ℝ) (t : ℝ) : I → ℝ := fun i => x i + t * d i

@[simp] theorem line_zero (x d : I → ℝ) : line x d 0 = x := by
  funext i
  simp [line]

theorem continuous_line (x d : I → ℝ) : Continuous (line x d) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

theorem line_apply_hasDerivAt (x d : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun u => line x d u i) (d i) t := by
  simpa only [line, one_mul, zero_add] using
    (hasDerivAt_const t (x i)).fun_add ((hasDerivAt_id' t).mul_const (d i))

variable [Fintype I] [DecidableEq I]

/-- The formal gradient computes the actual derivative on every affine line. -/
theorem aeval_line_hasDerivAt (P : MvPolynomial I ℚ) (x d : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => aeval (line x d u) P)
      (∑ i, aeval (line x d t) (pderiv i P) * d i) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simpa only [aeval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero] using
        hasDerivAt_const t (algebraMap ℚ ℝ a)
  | add P Q hP hQ =>
      simpa only [map_add, add_mul, Finset.sum_add_distrib] using hP.fun_add hQ
  | mul_X P j hP =>
      have h := hP.fun_mul (line_apply_hasDerivAt x d t j)
      convert h using 1
      · simp only [map_mul, aeval_X]
      · simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul,
          Finset.sum_add_distrib, pderiv_X, Pi.single_apply]
        simp only [apply_ite, map_one, map_zero, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring

theorem aeval_line_deriv (P : MvPolynomial I ℚ) (x d : I → ℝ) (t : ℝ) :
    deriv (fun u => aeval (line x d u) P) t =
      ∑ i, aeval (line x d t) (pderiv i P) * d i :=
  (aeval_line_hasDerivAt P x d t).deriv

/-- A genuine second derivative, expressed using the formal Hessian. -/
theorem aeval_line_hasDerivAt_deriv (P : MvPolynomial I ℚ)
    (x d : I → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun u => aeval (line x d u) P))
      (∑ i, (∑ j, aeval (line x d t) (pderiv j (pderiv i P)) * d j) * d i) t := by
  have heq : deriv (fun u => aeval (line x d u) P) =
      fun u => ∑ i, aeval (line x d u) (pderiv i P) * d i := by
    funext u
    exact aeval_line_deriv P x d u
  rw [heq]
  exact HasDerivAt.fun_sum fun i _ => (aeval_line_hasDerivAt (pderiv i P) x d t).mul_const (d i)

noncomputable def hessian (P : MvPolynomial I ℚ) (x : I → ℝ) : Matrix I I ℝ :=
  fun i j => aeval x (pderiv j (pderiv i P))

theorem aeval_line_second_derivative_zero (P : MvPolynomial I ℚ) (x d : I → ℝ) :
    deriv (deriv (fun u => aeval (line x d u) P)) 0 =
      ∑ i, ((hessian P x) *ᵥ d) i * d i := by
  simpa only [line_zero, hessian, Matrix.mulVec, dotProduct] using
    (aeval_line_hasDerivAt_deriv P x d 0).deriv

/-- Strict negative curvature in every nonzero direction excludes a Hessian kernel. -/
theorem hessian_det_ne_zero_of_negative_curvature (P : MvPolynomial I ℚ) (x : I → ℝ)
    (hcurv : ∀ d : I → ℝ, d ≠ 0 →
      deriv (deriv (fun u => aeval (line x d u) P)) 0 < 0) :
    (hessian P x).det ≠ 0 := by
  intro hdet
  obtain ⟨d, hd, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := hcurv d hd
  rw [aeval_line_second_derivative_zero, hzero] at h
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at h

/-- An unconstrained local maximum satisfies every formal gradient equation. -/
theorem pderiv_aeval_eq_zero_of_isLocalMax (P : MvPolynomial I ℚ) (x : I → ℝ)
    (hmax : IsLocalMax (fun z => aeval z P) x) (i : I) : aeval x (pderiv i P) = 0 := by
  have hline : IsLocalMax (fun t => aeval (line x (Pi.single i 1) t) P) 0 := by
    have hm : IsLocalMax (fun z => aeval z P) (line x (Pi.single i 1) 0) := by
      simpa only [line_zero] using hmax
    exact hm.comp_continuous (continuous_line x (Pi.single i 1)).continuousAt
  have h := hline.hasDerivAt_eq_zero (aeval_line_hasDerivAt P x (Pi.single i 1) 0)
  simpa only [line_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

end TuranUniversality.StructuralThree.PolynomialCalculus
