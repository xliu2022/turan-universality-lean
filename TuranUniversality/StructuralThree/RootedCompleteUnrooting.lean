module

public import TuranUniversality.StructuralThree.OrdinaryRootElimination
public import TuranUniversality.StructuralThree.RootedCompleteCompiler

@[expose] public section

/-! # Ordinary forbidden graphs for the complete supplied finite grammar

Compose the full rooted graph compiler with the actual bounded-root-search
compiler. The resulting forbidden graphs are ordinary finite three-graphs.
Their avoidance means exactly that the input graph has some partial rooting
whose actual outer/inner presentation satisfies the full semantic model.

The inner source graph, root-code table and finite logical list are still
supplied inputs. This composition does not generate the machine's complete
list or identify its extremal value, and it does not yet apply the canonical
homomorphic-closure transfer needed for the final density theorem.
-/

namespace TuranUniversality.StructuralThree.RootedCompleteUnrooting

open DecodedGuardedPatterns DecodedIdentificationFamilies PartialRootedPresentations RootedGraphSplit

universe u v w
variable {Roots : Type u} {Kind : Type v} {Block : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- An actual computable finite list of ordinary, unlabelled-in-use graphs. -/
def family {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (FiniteGraph 3) :=
  OrdinaryRootElimination.basis (RootedCompleteCompiler.family P E payload block L)

/-- Ordinary embeddings into the input graph have no label or sort constraint. -/
theorem family_spec {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : FiniteGraph 3) :
    Admits (RootedCompleteCompiler.family P E payload block L) G.2 ↔
      ∀ A ∈ family P E payload block L, ¬ A.Contains G :=
  OrdinaryRootElimination.basis_spec _ G

/-- The final ordinary basis is exactly the class admitting a full legal
partial-root presentation, including inner P-hom-freeness and all guards. -/
theorem exists_model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : FiniteGraph 3) :
    (∃ μ : Rooting Roots (Fin G.1),
      DecodedModelNormalization.IsModel P E payload block (expand L)
        (outer (graph G.2 μ)) (inner (graph G.2 μ)) (endpointData (graph G.2 μ))) ↔
      ∀ A ∈ family P E payload block L, ¬ A.Contains G := by
  rw [← family_spec P E payload block L G, admits_iff]
  exact exists_congr fun μ => (RootedCompleteCompiler.model_iff P E payload block L (graph G.2 μ) hpos).symm

/-- The supplied finite grammar's known local size bound gives precisely
the unrooting search-tree bound, after adding the inner forbidden source. -/
theorem family_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (A : FiniteGraph 3) (hA : A ∈ family P E payload block L) :
    A.1 ≤ OrdinaryRootElimination.witnessBound (Fintype.card Roots)
      (Fintype.card Roots + max n (max 6 (N + 2 * M))) := by
  apply (OrdinaryRootElimination.basis_order_le _ A hA).trans
  apply OrdinaryRootElimination.witnessBound_mono
  exact Finset.sup_le (RootedCompleteCompiler.family_order_le P E payload block L N M hN hM)

end TuranUniversality.StructuralThree.RootedCompleteUnrooting
