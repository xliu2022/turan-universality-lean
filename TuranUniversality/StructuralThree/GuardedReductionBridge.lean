module

public import TuranUniversality.StructuralThree.PositiveSupportBasis
public import TuranUniversality.StructuralThree.GuardedLegality

@[expose] public section

/-!
# Finite positive-pattern legal reduction: the actual graph interface

The finite forbidden list is an arbitrary input F.  Its *ordinary* finite
basis is the homomorphic closure Q(F), and legality is ordinary avoidance
on the actual strictly-positive support graph.  This formulation is
an auxiliary weighted-support formulation. It does not by itself generate
the V5 grammar or exclude forbidden witnesses through zero-weight vertices.
`EndpointPatternLegality` supplies the weight-independent finite predicate.
-/

namespace TuranUniversality.StructuralThree.GuardedReductionBridge

universe u v
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

/-- The constructed two-stage finite probability law has only legal
positive-support leaves, not just one arbitrary high-scoring leaf. -/
theorem legal_reduction_law
    (F : Finset (FiniteGraph r)) (G : RGraph V r)
    (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U)
    (hfree : familyFree (homomorphicClosure F) (positiveSupportGraph G x)) :
    ∃ C : ProtectedRandomReduction.Certificate G D U κ x,
      C.law.All (fun s =>
        familyFree (homomorphicClosure F) (positiveSupportGraph G s.2)) := by
  have hpos : PositiveHomFree F G x :=
    (positiveHomFree_iff_supported_free F G x).2 hfree
  obtain ⟨C⟩ := ProtectedRandomReduction.exists_certificate
    G D U hUD hG hκ x hx ha
  exact ⟨C, (C.all_positiveHomFree F hpos).imp
    (fun s hs => (positiveHomFree_iff_supported_free F G s.2).1 hs)⟩

/-- There is a legal reduced terminal weighting whose decorated score
is at least the original actual score. -/
theorem exists_legal_reduced_ge
    (F : Finset (FiniteGraph r)) (G : RGraph V r)
    (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U)
    (hfree : familyFree (homomorphicClosure F) (positiveSupportGraph G x)) :
    ∃ s : V × (V → ℝ),
      ProbabilityWeights s.2 ∧
      FiniteDecoratedReduction.Reduced G D s.2 ∧
      familyFree (homomorphicClosure F) (positiveSupportGraph G s.2) ∧
      G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 ≤
        ProtectedRandomReduction.terminalScore G κ s := by
  obtain ⟨C, hC⟩ := legal_reduction_law F G D U hUD hG hκ x hx ha hfree
  obtain ⟨s, hs, hscore⟩ :=
    C.law.exists_leaf_ge_expect (ProtectedRandomReduction.terminalScore G κ)
  exact ⟨s, C.probability.of_leaf hs, C.reduced.of_leaf hs,
    hC.of_leaf hs, C.mean_score.trans hscore⟩


/-- Literal row-copying preserves the ordinary forbidden-image basis
on the positive weighted host.  The selected endpoint must already have
positive original weight, as guaranteed by actual endpoint sampling. -/
theorem cloned_outer_supported_free
    {Roots : Type*} {Data : Type*}
    [Fintype Roots] [Fintype Data]
    [DecidableEq Roots] [DecidableEq Data]
    (F : Finset (FiniteGraph 3))
    (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hp : 0 < x (Sum.inr picked))
    (hfree : familyFree (homomorphicClosure F) (positiveSupportGraph G x)) :
    familyFree (homomorphicClosure F)
      (positiveSupportGraph (GuardedRootClone.graph G U picked) x) := by
  have hpos : PositiveHomFree F G x :=
    (positiveHomFree_iff_supported_free F G x).2 hfree
  have hpos' : PositiveHomFree F (GuardedRootClone.graph G U picked) x :=
    guardedClone_positiveHomFree F G x U picked hp hpos
  exact (positiveHomFree_iff_supported_free F _ x).1 hpos'

/-- The input is the *actual union* of a positive-pattern legal outer graph
and an inner graph supported on U.  The terminal inner coefficient is
computed from that same inner graph, not from a new optimum. -/
theorem exists_legal_reduced_ge_actual_inner
    (F : Finset (FiniteGraph 3)) (G J : RGraph V 3)
    (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U)
    (hfree : familyFree (homomorphicClosure F) (positiveSupportGraph G x)) :
    ∃ s : V × (V → ℝ),
      ProbabilityWeights s.2 ∧
      FiniteDecoratedReduction.Reduced G D s.2 ∧
      familyFree (homomorphicClosure F) (positiveSupportGraph G s.2) ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        ProtectedRandomReduction.terminalScore G (innerCoefficient J U x) s := by
  have hκ : 0 ≤ innerCoefficient J U x :=
    J.edgePolynomial_nonneg (innerWeights_nonneg U x (fun v _ => hx.1 v))
  obtain ⟨s, hp, hred, hfreeS, hscore⟩ :=
    exists_legal_reduced_ge F G D U hUD hG hκ x hx ha hfree
  refine ⟨s, hp, hred, hfreeS, ?_⟩
  rw [ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x
    (fun v _ => hx.1 v)]
  exact hscore

end TuranUniversality.StructuralThree.GuardedReductionBridge
