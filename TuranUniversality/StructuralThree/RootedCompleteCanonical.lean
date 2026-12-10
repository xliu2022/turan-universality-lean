module

public import TuranUniversality.StructuralThree.RootedCanonicalFamily
public import TuranUniversality.StructuralThree.RootedCompleteCompiler

@[expose] public section

/-! # The actual canonical forbidden family for the supplied complete grammar

Apply the direct canonical family construction to the full rooted catalogue,
including the inner forbidden graph, code constraints, positive rule list
and endpoint guards. The family is computed from these finite inputs and
contains exactly the bounded ordinary graphs that cannot map to any full
legal partial-root model.

On pair-covered graphs, ordinary avoidance is exactly existence of a full
legal partial-root model on the original carrier. General canonical graphs
and their blowups are free. The output size uses the proved root-search
bound followed by one private vertex for each unordered pair.

The machine-specific input list is still supplied. Density identification
and the manuscript's sharp extremal and phase conclusions are separate
from the structural family statements proved here.
-/

namespace TuranUniversality.StructuralThree.RootedCompleteCanonical

open DecodedGuardedPatterns DecodedIdentificationFamilies PartialRootedPresentations
  RootedGraphSplit RootedCanonicalClass

universe u v w t
variable {Roots : Type u} {Kind : Type v} {Block : Type w} {V : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kind] [DecidableEq Kind]
  [DecidableEq Block] [DecidableEq V]

/-- The actual computable direct family, with its sufficient cutoff
computed from the given inner graph, code table and positive rule list. -/
def family {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (FiniteGraph 3) :=
  RootedCanonicalFamily.family (RootedCompleteCompiler.family P E payload block L)
    (RootedCanonicalFamily.cutoff (RootedCompleteCompiler.family P E payload block L))

/-- The canonical meaning uses unrestricted ordinary homomorphisms into
finite graphs with genuine complete partial-root model presentations. -/
theorem canonical_iff_exists_model_hom {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (G : RGraph V 3) :
    Canonical (RootedCompleteCompiler.family P E payload block L) G ↔
      ∃ D : FiniteGraph 3, ∃ μ : Rooting Roots (Fin D.1),
        DecodedModelNormalization.IsModel P E payload block (expand L)
          (outer (graph D.2 μ)) (inner (graph D.2 μ)) (endpointData (graph D.2 μ)) ∧
        ∃ f, G.IsHom D.2 f := by
  constructor
  · rintro ⟨D, hD, f, hf⟩
    obtain ⟨μ, hμ⟩ := (admits_iff _ D.2).mp hD
    exact ⟨D, μ, (RootedCompleteCompiler.model_iff P E payload block L
      (graph D.2 μ) hpos).mp hμ, f, hf⟩
  · rintro ⟨D, μ, hμ, f, hf⟩
    exact ⟨D, (admits_iff _ D.2).mpr ⟨μ,
      (RootedCompleteCompiler.model_iff P E payload block L (graph D.2 μ) hpos).mpr hμ⟩,
      f, hf⟩

/-- The bounded family membership test is exactly nonexistence of a full
legal model target, without root labels on the ordinary source graph. -/
theorem mem_family_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) (A : FiniteGraph 3) :
    A ∈ family P E payload block L ↔
      A.1 ≤ RootedCanonicalFamily.cutoff (RootedCompleteCompiler.family P E payload block L) ∧
      ¬ ∃ D : FiniteGraph 3, ∃ μ : Rooting Roots (Fin D.1),
        DecodedModelNormalization.IsModel P E payload block (expand L)
          (outer (graph D.2 μ)) (inner (graph D.2 μ)) (endpointData (graph D.2 μ)) ∧
        ∃ f, A.2.IsHom D.2 f := by
  rw [family, RootedCanonicalFamily.mem_family,
    canonical_iff_exists_model_hom P E payload block L hpos A.2]

theorem homomorphicClosure_family {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    homomorphicClosure (family P E payload block L) = family P E payload block L :=
  RootedCanonicalFamily.homomorphicClosure_family _ _

/-- Ordinary-free and hom-free have the same meaning for this actual output. -/
theorem free_iff_homFree {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3) :
    familyFree (family P E payload block L) G ↔
      familyHomFree (family P E payload block L) G :=
  RootedCanonicalFamily.free_iff_homFree _ _ G

/-- An actual ordinary map to a complete legal model guarantees freeness
of the canonical output family, including all inverse homomorphic images. -/
theorem free_of_model_hom {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph V 3) (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
    (hmodel : DecodedModelNormalization.IsModel P E payload block (expand L)
      (outer (graph D.2 μ)) (inner (graph D.2 μ)) (endpointData (graph D.2 μ)))
    {f : V → Fin D.1} (hf : G.IsHom D.2 f) :
    familyFree (family P E payload block L) G :=
  RootedCanonicalFamily.canonical_familyFree _ _ G
    ((canonical_iff_exists_model_hom P E payload block L hpos G).mpr
      ⟨D, μ, hmodel, f, hf⟩)

/-- Pair coverage makes output avoidance exactly a full legal presentation
on the original finite vertex carrier. No edge or existence premise is hidden. -/
theorem exists_model_iff_of_pairCovered [Fintype V] {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (G : RGraph V 3) (hcov : G.CoversPairs) :
    (∃ μ : Rooting Roots V,
      DecodedModelNormalization.IsModel P E payload block (expand L)
        (outer (graph G μ)) (inner (graph G μ)) (endpointData (graph G μ))) ↔
      familyFree (family P E payload block L) G := by
  change _ ↔ familyFree (RootedCanonicalFamily.family _ _) G
  rw [RootedCanonicalFamily.free_iff_admits_of_pairCovered _ _ le_rfl G hcov, admits_iff]
  exact exists_congr fun μ =>
    (RootedCompleteCompiler.model_iff P E payload block L (graph G μ) hpos).symm

/-- The local input-size estimate passes through the complete root search
and then the exact private-pair extension count. -/
theorem cutoff_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M) :
    RootedCanonicalFamily.cutoff (RootedCompleteCompiler.family P E payload block L) ≤
      RootedCanonicalFamily.extensionOrder
        (OrdinaryRootElimination.witnessBound (Fintype.card Roots)
          (Fintype.card Roots + max n (max 6 (N + 2 * M)))) := by
  apply RootedCanonicalFamily.extensionOrder_mono
  apply OrdinaryRootElimination.witnessBound_mono
  exact Finset.sup_le (RootedCompleteCompiler.family_order_le P E payload block L N M hN hM)

theorem family_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (A : FiniteGraph 3) (hA : A ∈ family P E payload block L) :
    A.1 ≤ RootedCanonicalFamily.extensionOrder
      (OrdinaryRootElimination.witnessBound (Fintype.card Roots)
        (Fintype.card Roots + max n (max 6 (N + 2 * M)))) :=
  ((RootedCanonicalFamily.mem_family _ _ A).mp hA).1.trans
    (cutoff_le P E payload block L N M hN hM)

end TuranUniversality.StructuralThree.RootedCompleteCanonical
