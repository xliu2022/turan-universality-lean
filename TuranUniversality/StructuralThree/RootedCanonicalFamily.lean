module

public import TuranUniversality.StructuralThree.RootedCanonicalClass
public import TuranUniversality.StructuralThree.RootedOrdinaryLagrangian
public import TuranUniversality.Hypergraph.Extension

@[expose] public section

/-! # The finite canonical forbidden family of a supplied rooted graph list

Enumerate all noncanonical ordinary three-graphs up to a finite cutoff.
The actual canonical class is the inverse-homomorphism closure of graphs
admitting a legal partial rooting. Its complement is closed under simple
homomorphic images, so ordinary and homomorphic avoidance of this bounded
family agree.

At the explicit pair-extension cutoff, every pair-covered free graph admits
a legal partial rooting. The proof uses the actual private pair extension
of a bounded ordinary obstruction and the proved homomorphism-avoidance
equivalence. It therefore retains isolated core positions and works even
when the rooted input has an edgeless member. The separate nonempty-edge
output statement records the necessary edgeless-admissibility hypothesis.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalFamily

open PartialRootedPresentations PartialRootedMonotonicity RootedCanonicalClass

universe u v w
variable {Roots : Type u} {V : Type v} {W : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [DecidableEq W]

/-- The actual finite list of all noncanonical ordinary graphs below a cutoff. -/
def family (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) :
    Finset (FiniteGraph 3) :=
  FiniteGraph.forbiddenBasis (fun G : FiniteGraph 3 => Canonical F G.2) M

@[simp] theorem mem_family (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (A : FiniteGraph 3) :
    A ∈ family F M ↔ A.1 ≤ M ∧ ¬ Canonical F A.2 :=
  FiniteGraph.mem_forbiddenBasis _ _ _

theorem family_mono (F : Finset (RootedGraphPatterns.Packed Roots))
    {M N : ℕ} (hMN : M ≤ N) : family F M ⊆ family F N := by
  intro A hA
  obtain ⟨hsize, hbad⟩ := (mem_family F M A).mp hA
  exact (mem_family F N A).mpr ⟨hsize.trans hMN, hbad⟩

/-- Canonical graphs forbid every bounded noncanonical source even as a
homomorphic image; source vertices are allowed to collide. -/
theorem canonical_familyHomFree (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (G : RGraph V 3) (hG : Canonical F G) :
    familyHomFree (family F M) G := by
  intro A hA ⟨f, hf⟩
  exact ((mem_family F M A).mp hA).2 (hG.of_hom hf)

theorem canonical_familyFree (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (G : RGraph V 3) (hG : Canonical F G) :
    familyFree (family F M) G :=
  familyHomFree_free _ _ (canonical_familyHomFree F M G hG)

/-- An image cannot become canonical, since its witness would compose with
the source homomorphism; surjectivity preserves the order cutoff. -/
theorem family_closed_under_homomorphicImage
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    {A Q : FiniteGraph 3} (hA : A ∈ family F M)
    (hQ : IsHomomorphicImage A Q) : Q ∈ family F M := by
  obtain ⟨hsize, hbad⟩ := (mem_family F M A).mp hA
  have hord : Q.1 ≤ A.1 := by
    obtain ⟨f, hf, _⟩ := hQ
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hf
  apply (mem_family F M Q).mpr
  refine ⟨hord.trans hsize, ?_⟩
  intro hcan
  obtain ⟨f, hf⟩ := hQ.exists_hom
  exact hbad (hcan.of_hom hf)

theorem homomorphicClosure_family (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) : homomorphicClosure (family F M) = family F M := by
  ext Q
  constructor
  · intro hQ
    obtain ⟨_, A, hA, hAQ⟩ := (mem_homomorphicClosure _ Q).mp hQ
    exact family_closed_under_homomorphicImage F M hA hAQ
  · exact mem_homomorphicClosure_of_mem _

/-- Ordinary and homomorphic avoidance agree for the actual output family. -/
theorem free_iff_homFree (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (G : RGraph V 3) :
    familyFree (family F M) G ↔ familyHomFree (family F M) G := by
  have h := familyFree_homomorphicClosure_iff (family F M) G
  rwa [homomorphicClosure_family] at h

theorem free_of_hom (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (G : RGraph V 3) (H : RGraph W 3) {f : V → W} (hf : G.IsHom H f)
    (hH : familyFree (family F M) H) : familyFree (family F M) G := by
  apply (free_iff_homFree F M G).mpr
  exact familyHomFree_of_hom _ G H hf ((free_iff_homFree F M H).mp hH)

theorem blowup_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (G : RGraph V 3) (hG : familyFree (family F M) G) (sizes : V → ℕ) :
    familyFree (family F M) (G.blowup sizes) :=
  familyFree_blowup _ G ((free_iff_homFree F M G).mp hG) sizes

/-- Nonempty forbidden edges follow from actual edgeless admissibility,
which is not automatic for an arbitrary supplied rooted list. -/
theorem family_has_edges_of_edgeless
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hedgeless : ∀ G : FiniteGraph 3, G.2.edges = ∅ → Admits F G.2)
    {A : FiniteGraph 3} (hA : A ∈ family F M) : A.2.edges.Nonempty := by
  apply FiniteGraph.forbiddenBasis_has_edges _ M ?_ hA
  intro G hG
  exact ⟨G, hedgeless G hG, id, G.2.isHom_id⟩

theorem family_has_edges (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hF : ∀ A ∈ F, A.2.edges.Nonempty)
    {A : FiniteGraph 3} (hA : A ∈ family F M) : A.2.edges.Nonempty :=
  family_has_edges_of_edgeless F M
    (fun G hG => OrdinaryRootElimination.edgeless_admits F hF G.2 hG) hA

/-- Numbering a small actual noncanonical graph produces an output member
embedded in that same graph, including every isolated vertex. -/
theorem exists_family_embedding_of_not_canonical [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (G : RGraph V 3)
    (hsize : Fintype.card V ≤ M) (hbad : ¬ Canonical F G) :
    ∃ A ∈ family F M, ∃ f, A.2.IsEmbedding G f := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let A : FiniteGraph 3 := ⟨Fintype.card V, G.pullback e.toEmbedding⟩
  refine ⟨A, (mem_family F M A).mpr ⟨hsize, ?_⟩,
    e, G.pullback_equiv_embedding e⟩
  intro hA
  exact hbad (hA.of_hom (G.pullback_equiv_inverse e).isHom)

theorem canonical_of_free_of_card_le [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (G : RGraph V 3)
    (hsize : Fintype.card V ≤ M) (hfree : familyFree (family F M) G) :
    Canonical F G := by
  by_contra hbad
  obtain ⟨A, hA, f, hf⟩ := exists_family_embedding_of_not_canonical F M G hsize hbad
  exact hfree A hA ⟨f, hf⟩

theorem free_iff_canonical_of_card_le [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (G : RGraph V 3)
    (hsize : Fintype.card V ≤ M) :
    familyFree (family F M) G ↔ Canonical F G :=
  ⟨canonical_of_free_of_card_le F M G hsize, canonical_familyFree F M G⟩

/-- Every small induced subgraph of an output-free graph is canonical. -/
theorem canonical_induced_of_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (G : RGraph V 3)
    (hfree : familyFree (family F M) G) (T : Finset V) (hsize : T.card ≤ M) :
    Canonical F (G.induced T) := by
  apply canonical_of_free_of_card_le F M (G.induced T)
  · simpa only [Fintype.card_coe] using hsize
  · exact familyFree_of_embedding _ _ G (G.induced_isEmbedding T) hfree

/-- One private third vertex is added for each unordered pair of core vertices. -/
def extensionOrder (n : ℕ) : ℕ := n + n.choose 2

theorem extensionOrder_mono {n m : ℕ} (h : n ≤ m) :
    extensionOrder n ≤ extensionOrder m :=
  Nat.add_le_add h (Nat.choose_le_choose 2 h)

theorem card_extensionVertex [Fintype V] :
    Fintype.card (RGraph.ExtensionVertex V) = extensionOrder (Fintype.card V) := by
  simp [RGraph.ExtensionVertex, RGraph.VertexPair, extensionOrder, Fintype.card_finset_len]

/-- The root-search obstruction bound followed by actual pair covering. -/
def cutoff (F : Finset (RootedGraphPatterns.Packed Roots)) : ℕ :=
  extensionOrder (OrdinaryRootElimination.witnessBound (Fintype.card Roots)
    (OrdinaryRootElimination.sourceBound F))

/-- A canonical private extension embeds its core into an actual admissible
target, because an ordinary homomorphism is injective on that covered core. -/
theorem admits_of_pairExtension_canonical [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (A : RGraph V 3)
    (hA : Canonical F A.pairExtension) : Admits F A := by
  obtain ⟨D, hD, f, hf⟩ := hA
  exact admits_of_embedding F A D.2 (f ∘ Sum.inl)
    (A.extension_hom_core_embedding D.2 hf) hD

theorem not_canonical_pairExtension [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (A : RGraph V 3)
    (hA : ¬ Admits F A) : ¬ Canonical F A.pairExtension :=
  fun h => hA (admits_of_pairExtension_canonical F A h)

/-- A pair-covered output-free graph avoids every ordinary root-search
obstruction. Private extension vertices may collide under the actual map
into the host; the output family's homomorphic closure makes this sufficient. -/
theorem basis_free_of_pairCovered_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (hM : cutoff F ≤ M)
    (G : RGraph V 3) (hfree : familyFree (family F M) G) (hcov : G.CoversPairs) :
    familyFree (OrdinaryRootElimination.basis F) G := by
  intro A hA ⟨f, hf⟩
  have hbad : ¬ Admits F A.2 :=
    ((OrdinaryRootElimination.mem_basisAt F (OrdinaryRootElimination.sourceBound F) A).mp hA).2
  obtain ⟨g, hg, _⟩ := A.2.extension_hom_of_core_embedding G hcov hf
  have hExtfree : familyFree (family F M) A.2.pairExtension :=
    free_of_hom F M _ G hg hfree
  have hsize : Fintype.card (RGraph.ExtensionVertex (Fin A.1)) ≤ M := by
    rw [card_extensionVertex, Fintype.card_fin]
    exact (extensionOrder_mono (OrdinaryRootElimination.basis_order_le F A hA)).trans hM
  exact not_canonical_pairExtension F A.2 hbad
    (canonical_of_free_of_card_le F M A.2.pairExtension hsize hExtfree)

/-- The exact ordinary basis now supplies a legal partial rooting on the
original finite carrier. No nonempty-edge premise on the input is needed. -/
theorem admits_of_pairCovered_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (hM : cutoff F ≤ M)
    (G : RGraph V 3) (hfree : familyFree (family F M) G) (hcov : G.CoversPairs) :
    Admits F G :=
  (RootedOrdinaryLagrangian.admits_iff_familyFree F G).mpr
    (basis_free_of_pairCovered_free F M hM G hfree hcov)

theorem canonical_of_pairCovered_free [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (hM : cutoff F ≤ M)
    (G : RGraph V 3) (hfree : familyFree (family F M) G) (hcov : G.CoversPairs) :
    Canonical F G :=
  Canonical.of_admits (admits_of_pairCovered_free F M hM G hfree hcov)

theorem free_iff_canonical_of_pairCovered [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (hM : cutoff F ≤ M)
    (G : RGraph V 3) (hcov : G.CoversPairs) :
    familyFree (family F M) G ↔ Canonical F G :=
  ⟨fun h => canonical_of_pairCovered_free F M hM G h hcov, canonical_familyFree F M G⟩

theorem free_iff_admits_of_pairCovered [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) (hM : cutoff F ≤ M)
    (G : RGraph V 3) (hcov : G.CoversPairs) :
    familyFree (family F M) G ↔ Admits F G :=
  ⟨fun h => admits_of_pairCovered_free F M hM G h hcov,
    fun h => canonical_familyFree F M G (Canonical.of_admits h)⟩

end TuranUniversality.StructuralThree.RootedCanonicalFamily
