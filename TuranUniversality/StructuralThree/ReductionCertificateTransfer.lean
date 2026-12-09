module

public import TuranUniversality.StructuralThree.FiniteDecoratedReduction
public import TuranUniversality.StructuralThree.FiniteLawTransfer
public import TuranUniversality.Hypergraph.Lagrangian

@[expose] public section

/-! # Terminal estimates transferred by the constructed reduction

These corollaries use the actual certificate produced by finite random
reduction. A terminal bound is imposed on probability weightings with
pair-covered positive data support, then transferred to the original actual
graph and weights. This is an optimization statement for a fixed outer graph;
it does not assert closure of a forbidden-pattern grammar.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}
  {G : RGraph V r} {U : Finset V} {c : V} {κ : ℝ} {x : V → ℝ}

theorem score_le_of_reduced_bound (C : Certificate G U c κ x) (F : ℝ)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y → DecoratedMerge.score G c κ y ≤ F) :
    DecoratedMerge.score G c κ x ≤ F := by
  apply C.mean_score.trans
  apply FiniteLaw.expect_le
  exact (C.probability.and C.reduced).imp fun y hy => hbound y hy.1 hy.2

theorem outer_le_of_reduced_bound (C : Certificate G U c κ x) (F : ℝ)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y → G.edgePolynomial y ≤ F) :
    G.edgePolynomial x ≤ F := by
  rw [← C.mean_outer]
  apply FiniteLaw.expect_le
  exact (C.probability.and C.reduced).imp fun y hy => hbound y hy.1 hy.2

theorem category_linear_deficit (C : Certificate G U c κ x) (A : Finset V) (F d : ℝ)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y →
      d * (∑ v ∈ A, y v) ≤ F - DecoratedMerge.score G c κ y) :
    d * (∑ v ∈ A, x v) ≤ F - DecoratedMerge.score G c κ x := by
  apply C.law.linear_deficit (DecoratedMerge.score G c κ) (fun y => ∑ v ∈ A, y v)
    (DecoratedMerge.score G c κ x) F d (∑ v ∈ A, x v) C.mean_score (C.mean_category A)
  exact (C.probability.and C.reduced).imp fun y hy => hbound y hy.1 hy.2

theorem category_mass_le_deficit (C : Certificate G U c κ x) (A : Finset V) (F d : ℝ)
    (hd : 0 < d)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y →
      d * (∑ v ∈ A, y v) ≤ F - DecoratedMerge.score G c κ y) :
    (∑ v ∈ A, x v) ≤ (F - DecoratedMerge.score G c κ x) / d := by
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm]
  exact C.category_linear_deficit A F d hbound

/-- A cubic penalty in the active terminal mass controls the original
active mass, using its exact conserved expectation. -/
theorem active_cubic_deficit (C : Certificate G U c κ x) (F d : ℝ) (hd : 0 ≤ d)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y →
      d * (y c) ^ 3 ≤ F - DecoratedMerge.score G c κ y) :
    d * (x c) ^ 3 ≤ F - DecoratedMerge.score G c κ x := by
  apply C.law.cubic_deficit (DecoratedMerge.score G c κ) (fun y => y c)
    (DecoratedMerge.score G c κ x) F d (x c) hd
    (C.probability.imp fun y hy => hy.1 c) C.mean_score (C.mean_coordinate c)
  exact (C.probability.and C.reduced).imp fun y hy => hbound y hy.1 hy.2

theorem unmarked_outer_le (C : Certificate G U c 0 x) (F : ℝ)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y → G.edgePolynomial y ≤ F) :
    G.edgePolynomial x ≤ F := C.outer_le_of_reduced_bound F hbound

end TuranUniversality.StructuralThree.FiniteDecoratedReduction.Certificate

namespace TuranUniversality.StructuralThree.FiniteDecoratedReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

/-- Optimizing a fixed outer graph over all weightings gives the same upper
bounds as optimizing over pair-covered data supports. -/
theorem lagrangian_le_of_reduced_bound (G : RGraph V r) (U : Finset V) (c : V)
    (F : ℝ) (hF : 0 ≤ F)
    (hbound : ∀ y, ProbabilityWeights y → Reduced G U y → G.edgePolynomial y ≤ F) :
    G.lagrangian ≤ (r.factorial : ℝ) * F := by
  apply (G.lagrangian_le_iff (mul_nonneg (Nat.cast_nonneg _) hF)).mpr
  intro x hx
  obtain ⟨C⟩ := exists_certificate G U c (by norm_num : (0 : ℝ) ≤ 0) x hx
  exact mul_le_mul_of_nonneg_left (C.outer_le_of_reduced_bound F hbound) (Nat.cast_nonneg _)

end TuranUniversality.StructuralThree.FiniteDecoratedReduction
