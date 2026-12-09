module

public import TuranUniversality.StructuralThree.NondegenerateAlgebraic
public import TuranUniversality.StructuralThree.PolynomialCalculus

@[expose] public section

/-! # Algebraic coordinates at nondegenerate rational polynomial maxima

The calculus and algebraic bridges are composed here: a real local maximum
satisfies the gradient equations, while strict line curvature makes their
Jacobian nonsingular. No algebraicity premise is used.
-/

namespace TuranUniversality.StructuralThree.AlgebraicOptimization

open scoped BigOperators
open MvPolynomial

universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- A real local maximum of a rational polynomial has algebraic coordinates
whenever every nonzero direction has strictly negative second derivative. -/
theorem isAlgebraic_of_isLocalMax_of_negative_curvature
    (P : MvPolynomial I ℚ) (x : I → ℝ)
    (hmax : IsLocalMax (fun z => aeval z P) x)
    (hcurv : ∀ d : I → ℝ, d ≠ 0 →
      deriv (deriv (fun t => aeval (PolynomialCalculus.line x d t) P)) 0 < 0) :
    ∀ i, IsAlgebraic ℚ (x i) := by
  apply NondegenerateAlgebraic.isAlgebraic_of_det_ne_zero
    (fun i => pderiv i P) x
  · exact PolynomialCalculus.pderiv_aeval_eq_zero_of_isLocalMax P x hmax
  · exact PolynomialCalculus.hessian_det_ne_zero_of_negative_curvature P x hcurv

/-- In fact these coordinates generate a finite extension of the rationals. -/
theorem finite_adjoin_of_isLocalMax_of_negative_curvature
    (P : MvPolynomial I ℚ) (x : I → ℝ)
    (hmax : IsLocalMax (fun z => aeval z P) x)
    (hcurv : ∀ d : I → ℝ, d ≠ 0 →
      deriv (deriv (fun t => aeval (PolynomialCalculus.line x d t) P)) 0 < 0) :
    Module.Finite ℚ (IntermediateField.adjoin ℚ (Set.range x)) := by
  apply NondegenerateAlgebraic.finite_adjoin_of_det_ne_zero
    (fun i => pderiv i P) x
  · exact PolynomialCalculus.pderiv_aeval_eq_zero_of_isLocalMax P x hmax
  · exact PolynomialCalculus.hessian_det_ne_zero_of_negative_curvature P x hcurv

end TuranUniversality.StructuralThree.AlgebraicOptimization
