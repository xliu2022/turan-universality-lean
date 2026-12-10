module

public import TuranUniversality.StructuralThree.ActualCodeCompletion
public import TuranUniversality.StructuralThree.RootedGraphSplit
public import TuranUniversality.StructuralThree.TypedData

@[expose] public section

/-! # Direct score bounds for an actual fully declared rooted graph

The root-only term is bounded by the complete root triple polynomial. The
two-root term is bounded using the literal singleton declarations in the
outer part of the source graph. These bounds require no saturated model or
completion preserving the forbidden family. The one-root estimate is an
explicit input, and the actual data-only triple term is retained exactly.

The code family may be arbitrary. Instantiating it with matching-complement
codes recovers the existing macro coefficient without a second decoder.
-/

namespace TuranUniversality.StructuralThree.ActualDeclaredScore

open scoped BigOperators
open Weighted RootedGraphSplit

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind]

/-- The weight of the supplied allowed two-root code, before specializing
to complements of perfect matchings. -/
noncomputable def codeCoefficient (E : Kind → Finset (Finset Roots))
    (z : Roots → ℝ) (A : Kind) : ℝ :=
  ∑ p ∈ E A, ∏ i ∈ p, z i

omit [Fintype Kind] [DecidableEq Kind] in
@[simp] theorem codeCoefficient_matching (C : CodeSystem Roots Kind)
    (z : Roots → ℝ) (A : Kind) :
    codeCoefficient (StructuralThree.codePairs C) z A =
      StructuralThree.codeCoefficient C z A := rfl

omit [Fintype Roots] [Fintype Data] in
/-- Outer splitting retains every actual two-root incidence. Therefore
an actual declaration constrains the two-root link in the original graph. -/
theorem rootLink_subset_of_declared
    (E : Kind → Finset (Finset Roots)) (H : RGraph (Roots ⊕ Data) 3)
    (a : Data) (A : Kind)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {A}) :
    (RootedModel.ofRGraph H).rootLink a ⊆ E A := by
  have hmem : A ∈ GuardedRootCode.candidates E (outer H) a := by
    rw [hdecl]
    exact Finset.mem_singleton_self A
  have hc : GuardedRootCode.CodeCompatible E (outer H) a A := by
    simpa only [GuardedRootCode.candidates, Finset.mem_filter,
      Finset.mem_univ, true_and] using hmem
  apply (ActualCodeCompletion.compatible_iff_rootLink_subset E H a A).mp
  intro i j hij he
  apply hc i j hij
  exact (mem_outer H _).mpr ⟨he, by simp⟩

omit [Fintype Data] in
/-- An actual root-only contribution has only some of the complete root
triples; missing triples have nonnegative weight. -/
theorem rootTriples_weight_le (H : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∑ p ∈ (RootedModel.ofRGraph H).rootTriples, ∏ i ∈ p, z i) ≤
      elementary Finset.univ z 3 := by
  simpa only [RootedModel.contribution_three_eq] using
    (RootedModel.ofRGraph H).contribution_three_le_complete z (fun _ => 0) hz

omit [Fintype Roots] [Fintype Data] in
/-- The literal two-root link of a declared data vertex is bounded by
the coefficient of its actual declared code. -/
theorem rootLink_weight_le (E : Kind → Finset (Finset Roots))
    (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i)
    (a : Data) (A : Kind)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {A}) :
    (∑ p ∈ (RootedModel.ofRGraph H).rootLink a, ∏ i ∈ p, z i) ≤
      codeCoefficient E z A := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (rootLink_subset_of_declared E H a A hdecl)
  intro p _ _
  exact Finset.prod_nonneg fun i _ => hz i

omit [Fintype Roots] in
/-- The two-root contribution grouped by actual type fibers. Distinct
data vertices of a type are not identified. -/
theorem rootPairs_weight_le (E : Kind → Finset (Finset Roots))
    (H : RGraph (Roots ⊕ Data) 3) (kind : Data → Kind)
    (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})
    (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ a, 0 ≤ x a) :
    (∑ a, x a * ∑ p ∈ (RootedModel.ofRGraph H).rootLink a, ∏ i ∈ p, z i) ≤
      ∑ A, codeCoefficient E z A * (typePartition kind).mass x A := by
  rw [← sum_by_types kind x (codeCoefficient E z)]
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (rootLink_weight_le E H z hz a (kind a) (hdecl a)) (hx a)

/-- The direct four-shape upper bound. Only the one-root link estimate
is supplied; the zero-root edge contribution is the original graph's term. -/
theorem decomposition_bound (E : Kind → Finset (Finset Roots))
    (H : RGraph (Roots ⊕ Data) 3) (kind : Data → Kind)
    (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})
    (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ a, 0 ≤ x a)
    (oneRoot : Roots → ℝ)
    (honeRoot : ∀ i,
      (∑ p ∈ (RootedModel.ofRGraph H).dataLink i, ∏ a ∈ p, x a) ≤ oneRoot i) :
    H.edgePolynomial (Sum.elim z x) ≤
      elementary Finset.univ z 3 +
      (∑ A, codeCoefficient E z A * (typePartition kind).mass x A) +
      (∑ i, z i * oneRoot i) +
      (∑ p ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ p, x a) := by
  have hpoly := (RootedModel.ofRGraph H).edgePolynomial_links z x
  rw [RootedModel.toRGraph_ofRGraph] at hpoly
  rw [hpoly]
  apply add_le_add _ le_rfl
  apply add_le_add
  · exact add_le_add (rootTriples_weight_le H z hz)
      (rootPairs_weight_le E H kind hdecl z x hz hx)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (honeRoot i) (hz i)

/-- The same decomposition after aggregating an independently proved
one-root estimate, for example the seven actual physical module defects. -/
theorem decomposition_bound_of_sum (E : Kind → Finset (Finset Roots))
    (H : RGraph (Roots ⊕ Data) 3) (kind : Data → Kind)
    (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})
    (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ a, 0 ≤ x a)
    (oneRoot : ℝ)
    (honeRoot : (∑ i, z i * ∑ p ∈ (RootedModel.ofRGraph H).dataLink i,
      ∏ a ∈ p, x a) ≤ oneRoot) :
    H.edgePolynomial (Sum.elim z x) ≤
      elementary Finset.univ z 3 +
      (∑ A, codeCoefficient E z A * (typePartition kind).mass x A) +
      oneRoot +
      (∑ p ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ p, x a) := by
  have hpoly := (RootedModel.ofRGraph H).edgePolynomial_links z x
  rw [RootedModel.toRGraph_ofRGraph] at hpoly
  rw [hpoly]
  exact add_le_add
    (add_le_add (add_le_add (rootTriples_weight_le H z hz)
      (rootPairs_weight_le E H kind hdecl z x hz hx)) honeRoot) le_rfl

end TuranUniversality.StructuralThree.ActualDeclaredScore
