module

public import TuranUniversality.StructuralThree.PartialRootedPresentations
public import TuranUniversality.Hypergraph.FiniteBasis

@[expose] public section

/-! # Ordinary embedding closure of partial-rooted graph classes

A partial assignment on a host pulls back along an ordinary embedding.
Root values outside the image become unassigned. The exact data carriers
then give an actual root-fixing homomorphism between the two presentations.
Consequently admitting a legal partial rooting is closed under arbitrary
ordinary subgraph embeddings, including embeddings of isolated vertices.

The inverse assignment is used only inside an existence proof. The finite
class predicate and its decision procedure still use the previously
constructed computable exhaustive list of partial rootings.
-/

namespace TuranUniversality.StructuralThree.PartialRootedMonotonicity

open PartialRootedPresentations

universe u v w
variable {Roots : Type u} {V : Type v} {W : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V] [DecidableEq W]

omit [DecidableEq Roots] in
/-- Pulling a partial assignment back along an injection discards exactly
the root values outside its image and preserves the label of every image vertex. -/
theorem exists_pullback_rooting (ν : Rooting Roots W) (i : V ↪ W) :
    ∃ μ : Rooting Roots V,
      (∀ a x, μ.val a = some x ↔ ν.val a = some (i x)) ∧
      (∀ x, rootLabel ν (i x) = rootLabel μ x) := by
  let μ : Rooting Roots V := (ν.inverse.precompose i).inverse
  refine ⟨μ, ?_, ?_⟩
  · intro a x
    change (ν.inverse.precompose i).inverse.val a = some x ↔ _
    rw [Rooting.inverse_some_iff]
    change ν.inverse.val (i x) = some a ↔ _
    exact Rooting.inverse_some_iff ν (i x) a
  · intro x
    rw [rootLabel_eq_inverse, rootLabel_eq_inverse]
    change ν.inverse.val (i x) = (ν.inverse.precompose i).inverse.inverse.val x
    rw [Rooting.inverse_inverse]
    rfl

/-- The pulled-back data map is an actual graph homomorphism; roots that
are unused in the smaller presentation cause no artificial data vertices. -/
theorem exists_rooted_hom {r : ℕ} (G : RGraph V r) (H : RGraph W r)
    (ν : Rooting Roots W) (f : V → W) (hf : G.IsEmbedding H f) :
    ∃ μ : Rooting Roots V, ∃ g : Data μ → Data ν,
      (graph G μ).IsHom (graph H ν) (Sum.map id g) := by
  obtain ⟨μ, _, hlabels⟩ := exists_pullback_rooting ν ⟨f, hf.1⟩
  exact ⟨μ, dataMap μ ν f hlabels, graph_hom G H μ ν f hf.isHom hlabels⟩

section Finite

variable [Fintype V] [Fintype W]

/-- Legal partial rootings pull back along every ordinary graph embedding,
without requiring inducedness, surjectivity or nonempty carriers. -/
theorem admits_of_embedding (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (H : RGraph W 3) (f : V → W)
    (hf : G.IsEmbedding H f) (h : Admits F H) : Admits F G := by
  obtain ⟨ν, hν⟩ := (admits_iff F H).mp h
  obtain ⟨μ, g, hg⟩ := exists_rooted_hom G H ν f hf
  exact (admits_iff F G).mpr ⟨μ, RootedGraphPatterns.free_of_hom F _ _ g hg hν⟩

theorem admits_iff_of_embeddings (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (H : RGraph W 3) (f : V → W) (g : W → V)
    (hf : G.IsEmbedding H f) (hg : H.IsEmbedding G g) :
    Admits F G ↔ Admits F H :=
  ⟨admits_of_embedding F H G g hg, admits_of_embedding F G H f hf⟩

/-- In particular, an ordinary graph isomorphism preserves the class. -/
theorem admits_iff_of_equiv (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (H : RGraph W 3) (e : V ≃ W)
    (he : G.IsHom H e) (hs : H.IsHom G e.symm) :
    Admits F G ↔ Admits F H :=
  admits_iff_of_embeddings F G H e e.symm ⟨e.injective, he⟩ ⟨e.symm.injective, hs⟩

end Finite

/-- The ordinary finite graph class defined by existence of a legal partial rooting. -/
def finiteClass (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : FiniteGraph 3) : Prop := Admits F G.2

@[instance_reducible] def finiteClassDecidable
    (F : Finset (RootedGraphPatterns.Packed Roots)) (G : FiniteGraph 3) :
    Decidable (finiteClass F G) := inferInstanceAs (Decidable (Admits F G.2))

attribute [instance] finiteClassDecidable

/-- The exact monotonicity premise consumed by the finite forbidden-basis theorem. -/
theorem finiteClass_monotone (F : Finset (RootedGraphPatterns.Packed Roots)) :
    FiniteGraph.ClassMonotone (finiteClass F) := by
  intro A G hAG hG
  obtain ⟨f, hf⟩ := hAG
  exact admits_of_embedding F A.2 G.2 f hf hG

end TuranUniversality.StructuralThree.PartialRootedMonotonicity
