module

public import TuranUniversality.StructuralThree.MacroPolynomial

@[expose] public section

/-! # Executable rational averaging on the actual root blocks

The averaging procedure uses only the given finite root fibres, their sums,
and rational division. Its real interpretation is exactly the previously
proved root averaging, so probability mass and the actual macro score are
controlled without any optimization premise.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds] [DecidableEq Modules]

/-- The exact rational average on the actual block containing a root. -/
def averageRootRat (S : ScalarData Roots Kinds Modules) (z : Roots → ℚ) (i : Roots) : ℚ :=
  (∑ j ∈ S.rootFiber (S.rootBlock i), z j) / (S.rootFiber (S.rootBlock i)).card

/-- Root blocks are averaged and every type weight is retained. -/
def averageWeightsRat (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) : Roots ⊕ Kinds → ℚ :=
  Sum.elim (S.averageRootRat (fun i => p (.inl i))) (fun A => p (.inr A))

@[simp] theorem averageRootRat_cast (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℚ) (i : Roots) :
    (S.averageRootRat z i : ℝ) = S.averageRoots (fun j => (z j : ℝ)) i := by
  simp [averageRootRat, averageRoots, blockMean, blockMass]

theorem averageRootRat_eq_of_same_block (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℚ) (i j : Roots) (hij : S.rootBlock i = S.rootBlock j) :
    S.averageRootRat z i = S.averageRootRat z j := by
  simp only [averageRootRat, hij]

theorem averageWeightsRat_cast (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) :
    (fun a => (S.averageWeightsRat p a : ℝ)) =
      Sum.elim (S.averageRoots (fun i => (p (.inl i) : ℝ)))
        (fun A => (p (.inr A) : ℝ)) := by
  funext a
  cases a with
  | inl i => exact S.averageRootRat_cast _ i
  | inr A => rfl

theorem averageWeightsRat_nonneg (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) (hp : ∀ a, 0 ≤ p a) :
    ∀ a, 0 ≤ S.averageWeightsRat p a := by
  intro a
  cases a with
  | inl i => exact div_nonneg (Finset.sum_nonneg fun j _ => hp (.inl j)) (Nat.cast_nonneg _)
  | inr A => exact hp (.inr A)

theorem averageWeightsRat_blockConstant (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) :
    S.BlockConstant (fun i => (S.averageWeightsRat p (.inl i) : ℝ)) := by
  intro i j hij
  exact congrArg (fun r : ℚ => (r : ℝ)) (S.averageRootRat_eq_of_same_block _ i j hij)

variable [Fintype Kinds] [Fintype Modules]

theorem averageWeightsRat_cast_sum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) :
    (∑ a, (S.averageWeightsRat p a : ℝ)) = ∑ a, (p a : ℝ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [averageWeightsRat, Sum.elim_inl, Sum.elim_inr, S.averageRootRat_cast]
  exact congrArg (fun r => r + ∑ A, (p (.inr A) : ℝ))
    (S.rootMass_averageRoots (fun i => (p (.inl i) : ℝ)))

theorem averageWeightsRat_sum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) : (∑ a, S.averageWeightsRat p a) = ∑ a, p a := by
  exact_mod_cast S.averageWeightsRat_cast_sum p

theorem averageWeightsRat_cast_probability (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) (hp : ProbabilityWeights (fun a => (p a : ℝ))) :
    ProbabilityWeights (fun a => (S.averageWeightsRat p a : ℝ)) := by
  constructor
  · intro a
    cases a with
    | inl i =>
      change 0 ≤ (S.averageRootRat (fun j => p (.inl j)) i : ℝ)
      rw [S.averageRootRat_cast]
      exact S.averageRoots_nonneg _ (fun j => hp.1 (.inl j)) i
    | inr A => exact hp.1 (.inr A)
  · exact (S.averageWeightsRat_cast_sum p).trans hp.2

theorem jointPhi_le_averageWeightsRat (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) (hp : ∀ a, 0 ≤ (p a : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    S.jointPhi (fun a => (p a : ℝ)) ≤
      S.jointPhi (fun a => (S.averageWeightsRat p a : ℝ)) := by
  rw [S.averageWeightsRat_cast]
  exact S.phi_le_averageRoots _ _ (fun i => hp (.inl i)) (fun A => hp (.inr A)) hblocks

/-- The same score comparison holds for the executable rational evaluator. -/
theorem phiTerms_evalRat_le_averageWeightsRat (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℚ) (hp : ∀ a, 0 ≤ (p a : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    S.phiTerms.evalRat p ≤ S.phiTerms.evalRat (S.averageWeightsRat p) := by
  have h := S.jointPhi_le_averageWeightsRat p hp hblocks
  rw [← S.phiTerms_evalRat_cast, ← S.phiTerms_evalRat_cast] at h
  exact_mod_cast h

end TuranUniversality.StructuralThree.ScalarData
