module

public import TuranUniversality.StructuralThree.GuardedRootClone
public import TuranUniversality.StructuralThree.PositivePatternLegality
public import TuranUniversality.StructuralThree.ProtectedRandomReduction

@[expose] public section

/-!
# Actual positive-grammar closure for protected sampling and merging

In this auxiliary weighted predicate, a forbidden witness is a finite
edge-preserving map whose image vertices all have positive mass. The results
prove closure on that positive support, with all overlap quotients included.
They do not themselves rule out witnesses through zero-weight vertices;
`EndpointPatternLegality` treats the weight-independent finite rules.

Unlike an analytic inequality, these statements concern the *actual*
forbidden patterns on the weighted finite host, without assuming that
legality is preserved by reduction.
-/

namespace TuranUniversality.StructuralThree

universe u v
variable {V : Type u} {Roots : Type u} {Data : Type v}
  [DecidableEq V] [DecidableEq Roots] [DecidableEq Data]
  {r : ℕ}

/-- Randomly selecting an already-positive endpoint does not create a new
positive forbidden witness on the original outer graph. -/
theorem cloneWeights_positiveHomFree (F : Finset (FiniteGraph r))
    (G : RGraph V r) (x : V → ℝ) (U : Finset V) (u : V)
    (hu : 0 < x u) (hfree : PositiveHomFree F G x) :
    PositiveHomFree F G (RandomClone.weights x U u) := by
  apply PositiveHomFree.of_support_subset F G x _ _ hfree
  exact PositiveSupport.clone_positive_subset x U u hu

/-- Mass-proportional merging has no new strictly-positive vertex. -/
theorem mergeWeights_positiveHomFree (F : Finset (FiniteGraph r))
    (G : RGraph V r) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (ha : 0 < x a)
    (hfree : PositiveHomFree F G x) :
    PositiveHomFree F G (RandomMerge.weights x a b) := by
  apply PositiveHomFree.of_support_subset F G x _ _ hfree
  exact PositiveSupport.merge_positive_subset x a b hab ha

/-- All terminal leaves of the actual two-stage random reduction have
positive-pattern legality, including any zero-probability leaves. -/
theorem ProtectedRandomReduction.Certificate.all_positiveHomFree
    [Fintype V] {G : RGraph V r} {D U : Finset V}
    {κ : ℝ} {x : V → ℝ}
    (C : ProtectedRandomReduction.Certificate G D U κ x)
    (F : Finset (FiniteGraph r)) (hfree : PositiveHomFree F G x) :
    C.law.All (fun s => PositiveHomFree F G s.2) := by
  apply C.support_subset.imp
  intro s hs
  apply PositiveHomFree.of_support_subset F G x s.2 _ hfree
  intro v hv
  exact (RandomMerge.mem_positiveSupport x v).mp
    (hs ((RandomMerge.mem_positiveSupport s.2 v).mpr hv))

/-- A full outer-row copying operation is a genuine graph transformation,
not just the scalar endpoint-selection operation. Every new edge maps to an
old edge, so positive forbidden patterns stay absent. -/
theorem guardedClone_positiveHomFree
    [Fintype Roots] [Fintype Data]
    (F : Finset (FiniteGraph 3))
    (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hpicked : 0 < x (Sum.inr picked))
    (hfree : PositiveHomFree F G x) :
    PositiveHomFree F (GuardedRootClone.graph G U picked) x := by
  apply PositiveHomFree.of_hom F G _ x x
    (GuardedRootClone.graph_hom G U picked) _ hfree
  intro v hv
  cases v with
  | inl i => simpa [GuardedRootClone.collapse] using hv
  | inr a =>
      by_cases ha : a ∈ U
      · simpa [GuardedRootClone.collapse, ha] using hpicked
      · simpa [GuardedRootClone.collapse, ha] using hv

/-- An actual finite legal raw outcome exists whenever the original graph
is positive-hom-free, subject to the same endpoint and graph assumptions
as the previously constructed protected-reduction certificate.
This theorem does NOT assert that every concrete guarded failure is already
represented by the input F. -/
theorem exists_positiveLegal_terminal
    [Fintype V] (F : Finset (FiniteGraph r))
    (G : RGraph V r) (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U)
    (hfree : PositiveHomFree F G x) :
    ∃ s : V × (V → ℝ),
      ProbabilityWeights s.2 ∧
      FiniteDecoratedReduction.Reduced G D s.2 ∧
      PositiveHomFree F G s.2 ∧
      G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 ≤
        ProtectedRandomReduction.terminalScore G κ s := by
  obtain ⟨C⟩ := ProtectedRandomReduction.exists_certificate
    G D U hUD hG hκ x hx ha
  obtain ⟨s, hs, hscore⟩ :=
    C.law.exists_leaf_ge_expect (ProtectedRandomReduction.terminalScore G κ)
  exact ⟨s, C.probability.of_leaf hs, C.reduced.of_leaf hs,
    (C.all_positiveHomFree F hfree).of_leaf hs, C.mean_score.trans hscore⟩

end TuranUniversality.StructuralThree
