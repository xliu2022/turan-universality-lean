module

public import TuranUniversality.StructuralSuspension.Canonical
public import TuranUniversality.Density.HomomorphicClosure
public import TuranUniversality.Hypergraph.Relabel

@[expose] public section

/-! # The direct finite family of bounded noncanonical graphs

Every labelled noncanonical graph up to the prescribed cutoff is explicitly
enumerated. Since canonical presentations pull back along ordinary
homomorphisms, the output family is closed under finite homomorphic images.
Its ordinary-free class is consequently homomorphism-closed. On vertex sets
up to the cutoff, being output-family-free is exactly being canonical.

This file does not assert a density identity, a choice of sufficient cutoff,
or symmetrized stability. Those are separate structural obligations.
-/

namespace TuranUniversality.StructuralSuspension

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W] {s : ℕ}

/-- The actual finite enumeration of all labelled noncanonical graphs
whose vertex order does not exceed the cutoff. -/
def canonicalFamily (F : Finset (FiniteGraph 3)) (s M : ℕ) :
    Finset (FiniteGraph (s + 3)) :=
  FiniteGraph.forbiddenBasis (fun G : FiniteGraph (s + 3) => Canonical F G.2) M

@[simp] theorem mem_canonicalFamily (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (A : FiniteGraph (s + 3)) :
    A ∈ canonicalFamily F s M ↔ A.1 ≤ M ∧ ¬ Canonical F A.2 := by
  simp only [canonicalFamily, FiniteGraph.mem_forbiddenBasis]

/-- Any canonical graph avoids the entire output family as homomorphic
images, including images that identify nonadjacent vertices. -/
theorem Canonical.familyHomFree {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} (hG : Canonical F G) (M : ℕ) :
    familyHomFree (canonicalFamily F s M) G := by
  intro A hA ⟨f, hf⟩
  exact ((mem_canonicalFamily F s M A).mp hA).2 (hG.of_hom hf)

theorem Canonical.familyFree {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} (hG : Canonical F G) (M : ℕ) :
    familyFree (canonicalFamily F s M) G :=
  familyHomFree_free _ _ (hG.familyHomFree M)

/-- The nonempty-edge requirement is inherited from the input family. -/
theorem canonicalFamily_has_edges (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s M : ℕ)
    {A : FiniteGraph (s + 3)} (hA : A ∈ canonicalFamily F s M) :
    A.2.edges.Nonempty :=
  FiniteGraph.forbiddenBasis_has_edges _ M
    (fun G hG => Canonical.edgeless F hedges G.2 hG) hA

/-- Homomorphic images cannot become canonical: their presentations would
pull back to the noncanonical source. Surjectivity keeps the vertex cutoff. -/
theorem canonicalFamily_closed_under_homomorphicImage
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    {A Q : FiniteGraph (s + 3)} (hA : A ∈ canonicalFamily F s M)
    (hQ : IsHomomorphicImage A Q) : Q ∈ canonicalFamily F s M := by
  obtain ⟨hsize, hbad⟩ := (mem_canonicalFamily F s M A).mp hA
  have hord : Q.1 ≤ A.1 := by
    obtain ⟨f, hf, _⟩ := hQ
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hf
  apply (mem_canonicalFamily F s M Q).mpr
  refine ⟨hord.trans hsize, ?_⟩
  intro hcan
  obtain ⟨f, hf⟩ := hQ.exists_hom
  exact hbad (hcan.of_hom hf)

theorem homomorphicClosure_canonicalFamily
    (F : Finset (FiniteGraph 3)) (s M : ℕ) :
    homomorphicClosure (canonicalFamily F s M) = canonicalFamily F s M := by
  ext Q
  constructor
  · intro hQ
    obtain ⟨_, A, hA, hAQ⟩ := (mem_homomorphicClosure _ Q).mp hQ
    exact canonicalFamily_closed_under_homomorphicImage F s M hA hAQ
  · exact mem_homomorphicClosure_of_mem _

/-- Ordinary avoidance and homomorphism avoidance agree for this actual
finite family. No separate closure assumption is required. -/
theorem canonicalFamily_free_iff_homFree
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3)) :
    familyFree (canonicalFamily F s M) G ↔ familyHomFree (canonicalFamily F s M) G := by
  have h := familyFree_homomorphicClosure_iff (canonicalFamily F s M) G
  rwa [homomorphicClosure_canonicalFamily] at h

theorem canonicalFamily_free_of_hom
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (G : RGraph V (s + 3)) (H : RGraph W (s + 3))
    {f : V → W} (hf : G.IsHom H f)
    (hH : familyFree (canonicalFamily F s M) H) :
    familyFree (canonicalFamily F s M) G := by
  apply (canonicalFamily_free_iff_homFree F s M G).mpr
  exact familyHomFree_of_hom _ G H hf
    ((canonicalFamily_free_iff_homFree F s M H).mp hH)

theorem canonicalFamily_blowup_free [Fintype V]
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3))
    (hG : familyFree (canonicalFamily F s M) G) (sizes : V → ℕ) :
    familyFree (canonicalFamily F s M) (G.blowup sizes) :=
  familyFree_blowup _ G ((canonicalFamily_free_iff_homFree F s M G).mp hG) sizes

/-- A small noncanonical graph on an arbitrary finite carrier has an
actual member of the labelled output family embedded in it. -/
theorem exists_canonicalFamily_embedding_of_not_canonical [Fintype V]
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3))
    (hsize : Fintype.card V ≤ M) (hbad : ¬ Canonical F G) :
    ∃ A ∈ canonicalFamily F s M, ∃ f, A.2.IsEmbedding G f := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let A : FiniteGraph (s + 3) := ⟨Fintype.card V, G.pullback e.toEmbedding⟩
  refine ⟨A, (mem_canonicalFamily F s M A).mpr ⟨hsize, ?_⟩,
    e, G.pullback_equiv_embedding e⟩
  intro hA
  exact hbad (hA.of_embedding (G.pullback_equiv_inverse e))

theorem canonical_of_familyFree_of_card_le [Fintype V]
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3))
    (hsize : Fintype.card V ≤ M) (hfree : familyFree (canonicalFamily F s M) G) :
    Canonical F G := by
  by_contra hbad
  obtain ⟨A, hA, f, hf⟩ :=
    exists_canonicalFamily_embedding_of_not_canonical F s M G hsize hbad
  exact hfree A hA ⟨f, hf⟩

theorem canonicalFamily_free_iff_canonical_of_card_le [Fintype V]
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3))
    (hsize : Fintype.card V ≤ M) :
    familyFree (canonicalFamily F s M) G ↔ Canonical F G :=
  ⟨canonical_of_familyFree_of_card_le F s M G hsize, fun h => h.familyFree M⟩

/-- In a free host, every induced subgraph below the cutoff is canonical. -/
theorem canonical_induced_of_familyFree [Fintype V]
    (F : Finset (FiniteGraph 3)) (s M : ℕ) (G : RGraph V (s + 3))
    (hfree : familyFree (canonicalFamily F s M) G)
    (T : Finset V) (hsize : T.card ≤ M) : Canonical F (G.induced T) := by
  apply canonical_of_familyFree_of_card_le F s M (G.induced T)
  · simpa only [Fintype.card_coe] using hsize
  · exact familyFree_of_embedding _ _ G (G.induced_isEmbedding T) hfree

end TuranUniversality.StructuralSuspension
