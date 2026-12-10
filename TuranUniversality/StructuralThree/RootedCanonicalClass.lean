module

public import TuranUniversality.StructuralThree.OrdinaryRootElimination
public import TuranUniversality.Density.HomomorphicClosure
public import TuranUniversality.Density.WeightedHomPushforward
public import TuranUniversality.Hypergraph.InducedDegree

@[expose] public section

/-! # The canonical homomorphic closure of a supplied rooted graph family

The base class consists of ordinary graphs admitting a legal partial rooting.
Its canonical closure consists of ordinary graphs mapping to a finite member
of that base class. These maps are arbitrary ordinary hypergraph homomorphisms;
they are not the root-fixing, data-sorted realizations used inside a rooted
presentation.

Every canonical finite graph maps to a legal simple image with no more vertices
than the original graph. This gives an actual finite membership algorithm.
The class is closed under inverse homomorphisms and blowups, and on pair-covered
graphs canonical membership is exactly base-class membership.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalClass

open PartialRootedPresentations PartialRootedMonotonicity

universe u v w
variable {Roots : Type u} {V : Type v} {W : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [DecidableEq W]

/-- The ordinary inverse-homomorphism closure of the partial-rooted base class. -/
def Canonical (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) : Prop :=
  ∃ D : FiniteGraph 3, Admits F D.2 ∧ ∃ f, G.IsHom D.2 f

/-- The existential target is finite, but its ordinary homomorphism can
identify arbitrary nonadjacent source vertices. -/
theorem Canonical.of_hom {F : Finset (RootedGraphPatterns.Packed Roots)}
    {G : RGraph V 3} {H : RGraph W 3} (hH : Canonical F H)
    {f : V → W} (hf : G.IsHom H f) : Canonical F G := by
  obtain ⟨D, hD, g, hg⟩ := hH
  exact ⟨D, hD, g ∘ f, hg.comp hf⟩

theorem Canonical.of_embedding {F : Finset (RootedGraphPatterns.Packed Roots)}
    {G : RGraph V 3} {H : RGraph W 3} (hH : Canonical F H)
    {f : V → W} (hf : G.IsEmbedding H f) : Canonical F G :=
  hH.of_hom hf.isHom

/-- A legal base graph is canonical, after a finite relabeling of its carrier. -/
theorem Canonical.of_admits [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    (hG : Admits F G) : Canonical F G := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D : FiniteGraph 3 := ⟨Fintype.card V, G.pullback e.toEmbedding⟩
  exact ⟨D, admits_of_embedding F D.2 G e (G.pullback_equiv_embedding e) hG,
    e.symm, (G.pullback_equiv_inverse e).isHom⟩

/-- Passing to an exact simple image of the source makes the target size
bounded by the source order, retaining all source vertices including isolates. -/
theorem canonical_iff_exists_homomorphicImage
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : FiniteGraph 3) :
    Canonical F G.2 ↔
      ∃ Q : FiniteGraph 3, Q.1 ≤ G.1 ∧ IsHomomorphicImage G Q ∧ Admits F Q.2 := by
  constructor
  · rintro ⟨D, hD, f, hf⟩
    obtain ⟨Q, hsize, hQ, j, hj⟩ := exists_homomorphicImage_embedding G D.2 hf
    exact ⟨Q, hsize, hQ, admits_of_embedding F Q.2 D.2 j hj hD⟩
  · rintro ⟨Q, _, hQ, hlegal⟩
    obtain ⟨f, hf⟩ := hQ.exists_hom
    exact ⟨Q, hlegal, f, hf⟩

/-- The exhaustive list of legal simple homomorphic images is computable. -/
def canonicalTargets (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : FiniteGraph 3) : Finset (FiniteGraph 3) :=
  (homomorphicClosure {G}).filter fun Q => Admits F Q.2

@[simp] theorem mem_canonicalTargets
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G Q : FiniteGraph 3) :
    Q ∈ canonicalTargets F G ↔
      Q.1 ≤ G.1 ∧ IsHomomorphicImage G Q ∧ Admits F Q.2 := by
  simp [canonicalTargets, mem_homomorphicClosure, and_assoc]

theorem canonicalTargets_nonempty_iff
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : FiniteGraph 3) :
    (canonicalTargets F G).Nonempty ↔ Canonical F G.2 := by
  rw [canonical_iff_exists_homomorphicImage]
  exact exists_congr fun Q => mem_canonicalTargets F G Q

/-- The actual finite target bound works on every finite source carrier. -/
theorem Canonical.exists_bounded_target [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    (hG : Canonical F G) :
    ∃ D : FiniteGraph 3, D.1 ≤ Fintype.card V ∧ Admits F D.2 ∧
      ∃ f, G.IsHom D.2 f := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let A : FiniteGraph 3 := ⟨Fintype.card V, G.pullback e.toEmbedding⟩
  have hA : Canonical F A.2 := hG.of_hom (G.pullback_isHom e.toEmbedding)
  obtain ⟨Q, hsize, hQ, hlegal⟩ := (canonical_iff_exists_homomorphicImage F A).mp hA
  obtain ⟨f, hf⟩ := hQ.exists_hom
  exact ⟨Q, hsize, hlegal, f ∘ e.symm, hf.comp (G.pullback_equiv_inverse e).isHom⟩

theorem canonical_iff_bounded_target [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Canonical F G ↔ ∃ D ∈ FiniteGraph.bounded 3 (Fintype.card V),
      Admits F D.2 ∧ ∃ f, G.IsHom D.2 f := by
  constructor
  · intro hG
    obtain ⟨D, hsize, hD, f, hf⟩ := hG.exists_bounded_target
    exact ⟨D, (FiniteGraph.mem_bounded D).mpr hsize, hD, f, hf⟩
  · rintro ⟨D, _, hD, f, hf⟩
    exact ⟨D, hD, f, hf⟩

/-- Finite membership uses only bounded graph and function enumeration. -/
@[instance_reducible] def canonicalDecidable [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Decidable (Canonical F G) :=
  decidable_of_iff
    (∃ D ∈ FiniteGraph.bounded 3 (Fintype.card V),
      Admits F D.2 ∧ ∃ f, G.IsHom D.2 f)
    (canonical_iff_bounded_target F G).symm

attribute [instance] canonicalDecidable

/-- Pair coverage prevents every identification made by a homomorphism. -/
theorem admits_of_canonical_of_coversPairs [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3)
    (hG : Canonical F G) (hcov : G.CoversPairs) : Admits F G := by
  obtain ⟨D, hD, f, hf⟩ := hG
  exact admits_of_embedding F G D.2 f ⟨hcov.hom_injective hf, hf⟩ hD

theorem canonical_iff_admits_of_coversPairs [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3)
    (hcov : G.CoversPairs) : Canonical F G ↔ Admits F G :=
  ⟨fun h => admits_of_canonical_of_coversPairs F G h hcov, Canonical.of_admits⟩

theorem Canonical.pullback [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph W 3}
    (hG : Canonical F G) (f : V ↪ W) : Canonical F (G.pullback f) :=
  hG.of_hom (G.pullback_isHom f)

theorem Canonical.inverseImage [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph W 3}
    (hG : Canonical F G) (f : V → W) : Canonical F (G.inverseImage f) :=
  hG.of_hom (G.inverseImage_projection f)

theorem Canonical.induced [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    (hG : Canonical F G) (S : Finset V) : Canonical F (G.induced S) :=
  hG.of_embedding (G.induced_isEmbedding S)

theorem Canonical.blowup [Fintype V]
    {F : Finset (RootedGraphPatterns.Packed Roots)} {G : RGraph V 3}
    (hG : Canonical F G) (sizes : V → ℕ) : Canonical F (G.blowup sizes) :=
  hG.of_hom (G.blowup_projection sizes)

/-- The canonical class is exactly the subgraph closure of finite blowups
of base-class members. A balanced blowup with one clone slot per source
vertex already suffices. -/
theorem canonical_iff_embeds_blowup [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : RGraph V 3) :
    Canonical F G ↔ ∃ D : FiniteGraph 3, Admits F D.2 ∧
      ∃ f, G.IsEmbedding (D.2.blowup (fun _ => Fintype.card V)) f := by
  constructor
  · rintro ⟨D, hD, f, hf⟩
    exact ⟨D, hD, G.embedding_blowup_of_hom D.2 hf _ le_rfl⟩
  · rintro ⟨D, hD, f, hf⟩
    exact ((Canonical.of_admits hD).blowup (fun _ => Fintype.card V)).of_embedding hf

/-- An arbitrary supplied list need not allow edgeless models. This
explicit sufficient condition is retained at the canonical layer. -/
theorem Canonical.edgeless [Fintype V]
    (F : Finset (RootedGraphPatterns.Packed Roots))
    (hF : ∀ A ∈ F, A.2.edges.Nonempty) (G : RGraph V 3) (hG : G.edges = ∅) :
    Canonical F G :=
  Canonical.of_admits (OrdinaryRootElimination.edgeless_admits F hF G hG)

theorem canonical_classMonotone (F : Finset (RootedGraphPatterns.Packed Roots)) :
    FiniteGraph.ClassMonotone (fun G : FiniteGraph 3 => Canonical F G.2) := by
  rintro A G ⟨f, hf⟩ hG
  exact hG.of_embedding hf

end TuranUniversality.StructuralThree.RootedCanonicalClass
