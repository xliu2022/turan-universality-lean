module

public import TuranUniversality.StructuralThree.ActualShadowKernel
public import TuranUniversality.StructuralThree.QuadraticKernelTwins

@[expose] public section

/-! # The literal outer polynomial as a quadratic objective

For an actual outer three-graph, there is no data-only cubic term.  Its
polynomial is exactly the fixed root constant, the actual two-root linear
coefficients, and the actual weighted root-shadow kernel.  No completion,
coverage, or declaration hypothesis is used.
-/

namespace TuranUniversality.StructuralThree.ActualOuterObjective

open scoped BigOperators
open ActualShadowKernel

variable {Roots Data : Type*} [Fintype Roots] [Fintype Data]
  [DecidableEq Roots] [DecidableEq Data]

omit [Fintype Roots] [Fintype Data] in
theorem innerPolynomial_eq_zero (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (x : Data → ℝ) :
    ActualShadowKernel.innerPolynomial G x = 0 := by
  simp [ActualShadowKernel.innerPolynomial,
    (ActualRootedLinks.isOuter_iff_dataTriples_empty G).mp hG]

/-- The exact actual outer-graph objective used by the independent class
sampler. This identity holds for arbitrary real weights. -/
theorem edgePolynomial_eq (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (z : Roots → ℝ) (x : Data → ℝ) :
    G.edgePolynomial (Sum.elim z x) =
      QuadraticKernelTwins.objective (ActualShadowKernel.constant G z)
        (ActualShadowKernel.linear G z) (ActualShadowKernel.kernel G z) x := by
  rw [ActualShadowKernel.edgePolynomial_eq, innerPolynomial_eq_zero G hG,
    add_zero, QuadraticKernelTwins.objective_formula]
  unfold ActualShadowKernel.quadratic
  congr 1
  simp only [mul_comm (x _)]
  ring

end TuranUniversality.StructuralThree.ActualOuterObjective
