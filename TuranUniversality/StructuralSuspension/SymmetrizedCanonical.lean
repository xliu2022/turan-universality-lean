module

public import TuranUniversality.StructuralSuspension.PairCoveredCanonical
public import TuranUniversality.Hypergraph.Twins

@[expose] public section

/-! # Symmetrized free graphs have actual canonical presentations

The quotient is the actual induced graph on one representative of each
twin class. It inherits ordinary freeness and covers every pair. The
bounded pair-covering obstruction theorem makes this quotient canonical,
and the actual twin projection pulls its presentation back to the entire
original carrier, including any isolated vertices.
-/

namespace TuranUniversality.StructuralSuspension

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- A symmetrized member of the actual output-free class is canonical;
no minimum degree, order, or near-extremality hypothesis is needed. -/
theorem canonical_of_symmetrized_free
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3)
      (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (hsymm : G.Symmetrized) : Canonical F G := by
  classical
  have hQ : familyFree (canonicalFamily F s M) G.twinQuotient :=
    familyFree_of_embedding _ _ G G.twinQuotient_embedding hfree
  have hcan : Canonical F G.twinQuotient :=
    canonical_of_pairCovered_free F s M hedges hM G.twinQuotient hQ
      hsymm.twinQuotient_coversPairs
  exact hcan.of_hom G.twinProjection_isHom

end TuranUniversality.StructuralSuspension
