module

public import TuranUniversality.StructuralThree.MacroPolynomial
public import TuranUniversality.StructuralThree.MacroAffineChart

@[expose] public section

/-! # Rational polynomial in the actual affine coordinates

The coordinate polynomials are obtained by applying the existing affine
decoder to polynomial variables. Substitution into the actual macro
polynomial therefore encodes the restricted optimization problem exactly.
-/

namespace TuranUniversality.StructuralThree

universe u v w k

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

namespace MacroAffineChart

/-- Each actual weight is an affine polynomial in the independent coordinates. -/
noncomputable def coordinatePolynomial (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (a : Roots ⊕ Kinds) : MvPolynomial (Coord S A₀) ℚ :=
  decode S A₀ MvPolynomial.X a

omit [Fintype Modules] in
theorem aeval_coordinatePolynomial {K : Type k} [CommRing K] [Algebra ℚ K]
    (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) (x : Coord S A₀ → K)
    (a : Roots ⊕ Kinds) :
    MvPolynomial.aeval x (coordinatePolynomial S A₀ a) = decode S A₀ x a := by
  cases a with
  | inl i => simp [coordinatePolynomial, decode, decodeWithMass]
  | inr A =>
    by_cases h : A = A₀ <;> simp [coordinatePolynomial, decode, decodeWithMass, h]

omit [Fintype Modules] in
/-- Algebraic affine coordinates give algebraic actual root and type weights. -/
theorem decode_isAlgebraic {K : Type k} [CommRing K] [Algebra ℚ K]
    (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) (x : Coord S A₀ → K)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∀ a, IsAlgebraic ℚ (decode S A₀ x a) := by
  intro a
  rw [← aeval_coordinatePolynomial S A₀ x a]
  exact RationalPolynomialData.isAlgebraic_aeval (coordinatePolynomial S A₀ a) x hx

end MacroAffineChart

namespace ScalarData

/-- Rational substitution of the independent affine variables into the
actual macro polynomial. -/
noncomputable def chartPolynomial (S : ScalarData Roots Kinds Modules) (A₀ : Kinds) :
    MvPolynomial (MacroAffineChart.Coord S A₀) ℚ :=
  MvPolynomial.aeval (MacroAffineChart.coordinatePolynomial S A₀) S.phiPolynomial

theorem aeval_chartPolynomial (S : ScalarData Roots Kinds Modules) (A₀ : Kinds)
    (x : MacroAffineChart.Coord S A₀ → ℝ) :
    MvPolynomial.aeval x (S.chartPolynomial A₀) =
      S.jointPhi (MacroAffineChart.decode S A₀ x) := by
  unfold chartPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  simp_rw [MacroAffineChart.aeval_coordinatePolynomial]
  exact S.aeval_phiPolynomial (MacroAffineChart.decode S A₀ x)

end ScalarData

end TuranUniversality.StructuralThree
