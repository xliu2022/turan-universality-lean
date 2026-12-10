module

public import TuranUniversality.StructuralThree.PositiveInnerCleaning
public import TuranUniversality.StructuralThree.GuardedLegality

@[expose] public section

/-!
# Two positive classes of forbidden patterns: outer and marked-endpoint

This auxiliary weighted grammar forbids maps supported on vertices with
strictly positive weights. The protected construction also uses an outer
core with ONE inner endpoint certificate, whose private partners may lie
outside the fully guarded outer core. These are separate kinds of witnesses.
The manuscript's term "positive pattern" instead means a pattern specifying
present edges; it does not impose strict positivity of vertex weights.

`PositiveMixedLegal` is their exact finite semantic combination.  Unlike
an arbitrary homomorphism into `G ∪ J`, it respects the outer/inner edge
roles and can correctly replace private partners after cloning a row.

Instantiation with all finite STAR, phase and causal-window patterns
remains a separate finite-compilation obligation.
-/

namespace TuranUniversality.StructuralThree

universe u

/-- A finite outer pattern with one marked vertex required to carry a
positive inner-edge certificate.  Its two private partners are existential
in the target inner graph, NOT vertices of `outer`. -/
structure MarkedOuterPattern where
  count : ℕ
  outer : RGraph (Fin count) 3
  endpoint : Fin count

/-- Simultaneously forbid every pattern from a finite list of marked
outer cores, preserving each core's exact inner-endpoint role. -/
def PositiveMarkedFree {V : Type u} [DecidableEq V]
    (F : Finset MarkedOuterPattern) (G J : RGraph V 3)
    (x : V → ℝ) : Prop :=
  ∀ A ∈ F, PositiveEndpointFree A.outer A.endpoint G J x

/-- A finite positive grammar with both plain outer failures and one-inner-
endpoint failures.  All source patterns are uncoloured simple three-graphs,
but the semantic separation between G (outer) and J (inner) is explicit. -/
def PositiveMixedLegal {V : Type u} [DecidableEq V]
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph V 3) (x : V → ℝ) : Prop :=
  PositiveHomFree F G x ∧ PositiveMarkedFree M G J x

/-- Weight deletion preserves both classes of positive failures. -/
theorem PositiveMixedLegal.of_support_subset
    {V : Type u} [DecidableEq V]
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph V 3) (x y : V → ℝ)
    (hxy : ∀ v, 0 < y v → 0 < x v)
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M G J y := by
  refine ⟨PositiveHomFree.of_support_subset F G x y hxy hlegal.1, ?_⟩
  intro A hA
  exact PositiveEndpointFree.of_support_subset A.outer A.endpoint G J
    x y hxy (hlegal.2 A hA)

/-- Guarded endpoint cloning preserves both plain outer failures and
outer-core failures with a positive private inner-edge certificate.
The inner graph and all its weights remain unchanged throughout. -/
theorem PositiveMixedLegal.clone
    {Roots Data : Type*}
    [Fintype Roots] [Fintype Data]
    [DecidableEq Roots] [DecidableEq Data]
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : HasPositiveInnerEdge J x (Sum.inr picked))
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M (GuardedRootClone.graph G U picked) J x := by
  refine ⟨guardedClone_positiveHomFree F G x U picked hp.vertex_positive hlegal.1, ?_⟩
  intro A hA
  exact PositiveEndpointFree.clone A.outer A.endpoint G J x U picked
    hJ hp (hlegal.2 A hA)

/-- The cleaned inner graph has the same score and every retained endpoint
is a genuine positive certificate.  This is the finite normalization step
needed to apply `PositiveMixedLegal.clone` to an actual inner graph. -/
theorem PositiveMixedLegal.clean_score
    {V : Type u} [DecidableEq V]
    (J : RGraph V 3) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    (PositiveInnerCleaning.graph J x).edgePolynomial x = J.edgePolynomial x :=
  PositiveInnerCleaning.edgePolynomial_eq J x hx

end TuranUniversality.StructuralThree
