module

public import TuranUniversality.StructuralThree.RootAveraging
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

/-! # Rational polynomial data for the actual macro score

The executable data is a finite multiset of rational coefficients and
multisets of variables. Repeated variables and repeated monomials are kept,
so the construction uses only the actual finite edges and module domains.
Its interpretation in mathlib's multivariate polynomial ring evaluates to
the existing macro score at every real weighting.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

/-- Finite rational monomial data, without a choice of ordering of variables. -/
abbrev RationalPolynomialData (V : Type u) := Multiset (ℚ × Multiset V)

namespace RationalPolynomialData

variable {V : Type u}

/-- Exact executable rational evaluation of the finite monomial data. -/
def evalRat (T : RationalPolynomialData V) (p : V → ℚ) : ℚ :=
  (T.map fun t => t.1 * (t.2.map p).prod).sum

/-- Evaluation in an arbitrary rational algebra. -/
def eval {K : Type v} [CommRing K] [Algebra ℚ K]
    (T : RationalPolynomialData V) (p : V → K) : K :=
  (T.map fun t => algebraMap ℚ K t.1 * (t.2.map p).prod).sum

/-- The standard polynomial represented by the actual finite data. The
interpretation uses mathlib's noncomputable polynomial operations. -/
noncomputable def toPolynomial (T : RationalPolynomialData V) : MvPolynomial V ℚ :=
  (T.map fun t => MvPolynomial.C t.1 * (t.2.map MvPolynomial.X).prod).sum

theorem evalRat_eq_eval (T : RationalPolynomialData V) (p : V → ℚ) :
    T.evalRat p = T.eval p := rfl

theorem aeval_toPolynomial {K : Type v} [CommRing K] [Algebra ℚ K]
    (T : RationalPolynomialData V) (p : V → K) :
    MvPolynomial.aeval p T.toPolynomial = T.eval p := by
  simp [toPolynomial, eval, map_multiset_sum, map_multiset_prod, Multiset.map_map]

theorem eval_add {K : Type v} [CommRing K] [Algebra ℚ K]
    (T U : RationalPolynomialData V) (p : V → K) :
    (T + U).eval p = T.eval p + U.eval p := by
  simp [eval]

theorem eval_finset_bind {K : Type v} [CommRing K] [Algebra ℚ K]
    {I : Type w} (s : Finset I) (f : I → RationalPolynomialData V) (p : V → K) :
    eval (s.val.bind f) p = ∑ i ∈ s, (f i).eval p := by
  simp [eval, Multiset.map_bind, Multiset.sum_bind, Finset.sum_map_val]

theorem eval_finset_map {K : Type v} [CommRing K] [Algebra ℚ K]
    {I : Type w} (s : Finset I) (f : I → ℚ × Multiset V) (p : V → K) :
    eval (s.val.map f) p =
      ∑ i ∈ s, algebraMap ℚ K (f i).1 * (((f i).2).map p).prod := by
  simp [eval, Multiset.map_map, Finset.sum_map_val]

/-- Every rational polynomial preserves algebraicity of its coordinates. -/
theorem isAlgebraic_aeval {K : Type v} [CommRing K] [Algebra ℚ K]
    (f : MvPolynomial V ℚ) (p : V → K) (hp : ∀ i, IsAlgebraic ℚ (p i)) :
    IsAlgebraic ℚ (MvPolynomial.aeval p f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using isAlgebraic_algebraMap (R := ℚ) c
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf => simpa only [map_mul, MvPolynomial.aeval_X] using hf.mul (hp i)

end RationalPolynomialData

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- Executable rational monomial data for every actual term of `phi`.
The positive half-square and negative cross-domain terms are recorded
explicitly, including their actual root and type variables. -/
def phiTerms (S : ScalarData Roots Kinds Modules) : RationalPolynomialData (Roots ⊕ Kinds) :=
  ((Finset.univ : Finset Roots).powersetCard 3).val.map
      (fun e => (1, e.val.map Sum.inl)) +
    (Finset.univ : Finset Kinds).val.bind (fun A =>
      (codePairs S.codes A).val.map (fun e => (1, e.val.map Sum.inl + {Sum.inr A}))) +
    (Finset.univ : Finset Roots).val.bind (fun r =>
      ((Finset.univ : Finset Kinds).powersetCard 2).val.map
        (fun e => (1, {Sum.inl r} + e.val.map Sum.inr))) +
    (Finset.univ : Finset Modules).val.bind (fun e =>
      (S.moduleRoots e).val.bind (fun r =>
        ((S.modules e).leftTypes ∪ (S.modules e).rightTypes).val.map
            (fun A => (1 / 2, {Sum.inl r, Sum.inr A, Sum.inr A})) +
          (S.modules e).leftTypes.val.bind (fun A =>
            (S.modules e).rightTypes.val.map
              (fun B => (-1, {Sum.inl r, Sum.inr A, Sum.inr B})))))

/-- The actual macro polynomial over the rational coefficient field. -/
noncomputable def phiPolynomial (S : ScalarData Roots Kinds Modules) :
    MvPolynomial (Roots ⊕ Kinds) ℚ := S.phiTerms.toPolynomial

/-- A polymorphic expansion of the rational polynomial in any rational algebra. -/
theorem aeval_phiPolynomial_expanded {K : Type*} [CommRing K] [Algebra ℚ K]
    (S : ScalarData Roots Kinds Modules) (p : Roots ⊕ Kinds → K) :
    MvPolynomial.aeval p S.phiPolynomial =
      (∑ e ∈ (Finset.univ : Finset Roots).powersetCard 3, ∏ r ∈ e, p (.inl r)) +
      (∑ A, (∑ e ∈ codePairs S.codes A, ∏ r ∈ e, p (.inl r)) * p (.inr A)) +
      (∑ r, p (.inl r)) *
        (∑ e ∈ (Finset.univ : Finset Kinds).powersetCard 2, ∏ A ∈ e, p (.inr A)) +
      ∑ e, (∑ r ∈ S.moduleRoots e, p (.inl r)) *
        (algebraMap ℚ K (1 / 2) *
            (∑ A ∈ (S.modules e).leftTypes ∪ (S.modules e).rightTypes, (p (.inr A)) ^ 2) -
          (∑ A ∈ (S.modules e).leftTypes, p (.inr A)) *
            (∑ A ∈ (S.modules e).rightTypes, p (.inr A))) := by
  unfold phiPolynomial
  rw [RationalPolynomialData.aeval_toPolynomial]
  unfold phiTerms
  simp only [RationalPolynomialData.eval_add, RationalPolynomialData.eval_finset_bind,
    RationalPolynomialData.eval_finset_map, map_one, map_neg, Multiset.map_add,
    Multiset.prod_add, Multiset.map_map, Function.comp_apply, Multiset.insert_eq_cons,
    Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_cons,
    Multiset.prod_cons, one_mul, Finset.prod_map_val]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · apply congrArg (fun t => _ + t)
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_mul]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Finset.mul_sum, mul_sub, neg_one_mul, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro A _
      ring
    · apply congrArg Neg.neg
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- Evaluation agrees with the existing actual macro score at every real
weighting, without sign, mass, or block-constancy assumptions. -/
theorem aeval_phiPolynomial (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) :
    MvPolynomial.aeval p S.phiPolynomial = S.jointPhi p := by
  rw [S.aeval_phiPolynomial_expanded]
  unfold jointPhi phi elementary codeCoefficient rootMass correction moduleWeight ModuleData.correction
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  norm_num
  ring

theorem aeval_phiPolynomial_sum (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    MvPolynomial.aeval (Sum.elim z y) S.phiPolynomial = S.phi z y :=
  S.aeval_phiPolynomial (Sum.elim z y)

/-- The exact rational evaluator computes values consistent with the real score. -/
theorem phiTerms_evalRat_cast (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) :
    (S.phiTerms.evalRat p : ℝ) = S.jointPhi (fun i => (p i : ℝ)) := by
  rw [← S.aeval_phiPolynomial]
  unfold phiPolynomial
  rw [RationalPolynomialData.aeval_toPolynomial]
  simp [RationalPolynomialData.evalRat, RationalPolynomialData.eval,
    Rat.cast_multiset_sum, Rat.cast_multiset_prod, Multiset.map_map]

theorem jointPhi_isAlgebraic (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : ∀ i, IsAlgebraic ℚ (p i)) :
    IsAlgebraic ℚ (S.jointPhi p) := by
  rw [← S.aeval_phiPolynomial]
  exact RationalPolynomialData.isAlgebraic_aeval S.phiPolynomial p hp

theorem phi_isAlgebraic (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ)
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (hy : ∀ A, IsAlgebraic ℚ (y A)) :
    IsAlgebraic ℚ (S.phi z y) := by
  apply S.jointPhi_isAlgebraic (Sum.elim z y)
  intro a
  cases a with
  | inl i => exact hz i
  | inr A => exact hy A

end ScalarData

end TuranUniversality.StructuralThree
