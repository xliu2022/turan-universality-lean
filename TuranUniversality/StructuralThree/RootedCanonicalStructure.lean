module

public import TuranUniversality.StructuralThree.RootedCanonicalFamily
public import TuranUniversality.Hypergraph.Symmetrization

@[expose] public section

/-! # Actual canonical symmetrization for the computed ordinary family

The independent-twin quotient embeds into the original symmetrized graph
and covers pairs. The bounded canonical-family theorem therefore makes
the quotient a legal base and its blowup canonical. Applying the existing
finite clone potential gives a canonical graph on the original carrier
with no fewer edges. This is exact finite symmetrization, not an edit
stability or a classification of arbitrary near-extremal graphs.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalStructure

open RootedCanonicalClass

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V]

theorem canonical_of_symmetrized_free
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G)
    (hsymm : G.Symmetrized) : Canonical F G := by
  classical
  have hQ : familyFree (RootedCanonicalFamily.family F M) G.twinQuotient :=
    familyFree_of_embedding _ _ G G.twinQuotient_embedding hfree
  have hcan := RootedCanonicalFamily.canonical_of_pairCovered_free F M hM
    G.twinQuotient hQ hsymm.twinQuotient_coversPairs
  exact hcan.of_hom G.twinProjection_isHom

theorem free_iff_canonical_of_symmetrized
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hsymm : G.Symmetrized) :
    familyFree (RootedCanonicalFamily.family F M) G ↔ Canonical F G :=
  ⟨fun h => canonical_of_symmetrized_free F M hM G h hsymm,
    RootedCanonicalFamily.canonical_familyFree F M G⟩

/-- The resulting canonical graph uses the original vertex carrier, is
symmetrized, maps homomorphically to the input, and has at least as many edges. -/
theorem exists_canonical_symmetrization
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G) :
    ∃ H : RGraph V 3, H.Symmetrized ∧ Canonical F H ∧
      familyFree (RootedCanonicalFamily.family F M) H ∧
      G.edges.card ≤ H.edges.card ∧ ∃ f : V → V, H.IsHom G f := by
  obtain ⟨H, hsymm, hcard, f, hf⟩ := G.exists_symmetrized_hom
  have hH := RootedCanonicalFamily.free_of_hom F M H G hf hfree
  exact ⟨H, hsymm, canonical_of_symmetrized_free F M hM H hH hsymm,
    hH, hcard, f, hf⟩

/-- When an ordinary extremal host exists at every order, one can choose
it canonical and symmetrized without changing its exact extremal edge count. -/
theorem exists_canonical_extremal
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M)
    (hedges : ∀ A ∈ RootedCanonicalFamily.family F M, A.2.edges.Nonempty) (n : ℕ) :
    ∃ H : RGraph (Fin n) 3, H.Symmetrized ∧ Canonical F H ∧
      familyFree (RootedCanonicalFamily.family F M) H ∧
      H.edges.card = familyExtremalNumber (RootedCanonicalFamily.family F M) n := by
  obtain ⟨G, hG, hcard⟩ := exists_family_extremal (RootedCanonicalFamily.family F M) hedges n
  obtain ⟨H, hsymm, hcan, hH, hle, _⟩ := exists_canonical_symmetrization F M hM G hG
  refine ⟨H, hsymm, hcan, hH, le_antisymm
    (edge_card_le_familyExtremalNumber _ H hH) ?_⟩
  simpa only [hcard] using hle

end TuranUniversality.StructuralThree.RootedCanonicalStructure
