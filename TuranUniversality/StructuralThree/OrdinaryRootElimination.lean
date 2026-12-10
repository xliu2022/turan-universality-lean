module

public import TuranUniversality.StructuralThree.PartialRootedObstructions
public import TuranUniversality.StructuralThree.PartialRootedMonotonicity
public import TuranUniversality.Hypergraph.FiniteBasis
public import TuranUniversality.Hypergraph.Relabel

@[expose] public section

/-! # An effective ordinary forbidden basis for a supplied rooted graph family

Every failed partial rooting has an actual bounded positive graph witness.
Repairing it must assign a new root inside that witness. The existing finite
root-search theorem therefore gives a small nonmember of the partial-rooting
class. Enumerating all such small ordinary graphs yields an explicit finite
forbidden family, with no distinguished roots in its members or embeddings.

This is ordinary subgraph avoidance for the class of graphs admitting a
rooted-family-free partial presentation. It is not yet the homomorphic
closure/canonical class, a Turan-density theorem, or the construction of the
manuscript's machine-specific input rule list.
-/

namespace TuranUniversality.StructuralThree.OrdinaryRootElimination

open PartialRootedPresentations PartialRootedMonotonicity

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V]

/-- The finite-root search-tree bound from the manuscript's unrooting lemma. -/
def witnessBound (q w : ℕ) : ℕ :=
  w * ∑ j ∈ Finset.range (q + 1), (q * w) ^ j

theorem witnessBound_mono (q : ℕ) {w W : ℕ} (h : w ≤ W) :
    witnessBound q w ≤ witnessBound q W := by
  exact Nat.mul_le_mul h (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left' (Nat.mul_le_mul_left q h) j)

/-- Actual nonmembers can be numbered without changing their embedding
into the original graph or their failure to admit a legal partial rooting. -/
theorem finiteClass_bounded (F : Finset (RootedGraphPatterns.Packed Roots)) (w : ℕ)
    (hw : ∀ A ∈ F, RootedGraphPatterns.order A ≤ w)
    (G : FiniteGraph 3) (hG : ¬ finiteClass F G) :
    ∃ A : FiniteGraph 3, A.1 ≤ witnessBound (Fintype.card Roots) w ∧
      ¬ finiteClass F A ∧ A.Contains G := by
  classical
  obtain ⟨T, hT, hbad⟩ := PartialRootedObstructions.bounded_nonmember F w hw G.2 hG
  let J := G.2.pullback (Function.Embedding.subtype (· ∈ T))
  let e : Fin T.card ≃ T := Fintype.equivOfCardEq (by simp)
  let K := J.pullback e.toEmbedding
  refine ⟨⟨T.card, K⟩, hT, ?_, ?_⟩
  · intro hK
    exact hbad (admits_of_embedding F J K e.symm (J.pullback_equiv_inverse e) hK)
  · exact ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective,
      (G.2.pullback_isHom _).comp (J.pullback_isHom e.toEmbedding)⟩

/-- Computably enumerate ordinary graphs failing the actual partial-rooting
test, up to the supplied witness-order search bound. -/
def basisAt (F : Finset (RootedGraphPatterns.Packed Roots)) (w : ℕ) :
    Finset (FiniteGraph 3) :=
  FiniteGraph.forbiddenBasis (finiteClass F) (witnessBound (Fintype.card Roots) w)

@[simp] theorem mem_basisAt (F : Finset (RootedGraphPatterns.Packed Roots)) (w : ℕ)
    (A : FiniteGraph 3) :
    A ∈ basisAt F w ↔ A.1 ≤ witnessBound (Fintype.card Roots) w ∧ ¬ finiteClass F A :=
  FiniteGraph.mem_forbiddenBasis _ _ _

/-- Exact ordinary unlabelled subgraph avoidance. All maps in `Contains`
are ordinary embeddings; no root labels or data sorts constrain them. -/
theorem basisAt_spec (F : Finset (RootedGraphPatterns.Packed Roots)) (w : ℕ)
    (hw : ∀ A ∈ F, RootedGraphPatterns.order A ≤ w) (G : FiniteGraph 3) :
    Admits F G.2 ↔ ∀ A ∈ basisAt F w, ¬ A.Contains G :=
  FiniteGraph.forbiddenBasis_spec (finiteClass F) _ (finiteClass_monotone F)
    (finiteClass_bounded F w hw) G

/-- The actual maximum source order, computed from the supplied finite list. -/
def sourceBound (F : Finset (RootedGraphPatterns.Packed Roots)) : ℕ :=
  F.sup RootedGraphPatterns.order

theorem order_le_sourceBound (F : Finset (RootedGraphPatterns.Packed Roots))
    (A : RootedGraphPatterns.Packed Roots) (hA : A ∈ F) :
    RootedGraphPatterns.order A ≤ sourceBound F := Finset.le_sup hA

/-- A total compiler from finite rooted graph lists to finite ordinary
forbidden graph lists; its order bound is computed from the input. -/
def basis (F : Finset (RootedGraphPatterns.Packed Roots)) : Finset (FiniteGraph 3) :=
  basisAt F (sourceBound F)

theorem basis_spec (F : Finset (RootedGraphPatterns.Packed Roots)) (G : FiniteGraph 3) :
    Admits F G.2 ↔ ∀ A ∈ basis F, ¬ A.Contains G :=
  basisAt_spec F (sourceBound F) (order_le_sourceBound F) G

theorem basis_order_le (F : Finset (RootedGraphPatterns.Packed Roots))
    (A : FiniteGraph 3) (hA : A ∈ basis F) :
    A.1 ≤ witnessBound (Fintype.card Roots) (sourceBound F) :=
  ((mem_basisAt F (sourceBound F) A).mp hA).1

/-- If each rooted obstruction contains an edge, every edgeless ordinary
graph admits the empty rooting. This premise is necessary for arbitrary lists. -/
theorem edgeless_admits [Fintype V] (F : Finset (RootedGraphPatterns.Packed Roots))
    (hF : ∀ A ∈ F, A.2.edges.Nonempty) (G : RGraph V 3) (hG : G.edges = ∅) :
    Admits F G := by
  apply (admits_iff F G).mpr
  refine ⟨Rooting.empty, ?_⟩
  intro A hA hreal
  obtain ⟨f, hf⟩ := hreal
  obtain ⟨e, he⟩ := hF A hA
  have hh := hf e he
  simp [graph, hG] at hh

/-- Under the explicit edgeless-class condition, the ordinary basis has
no edgeless forbidden member. -/
theorem basisAt_has_edges (F : Finset (RootedGraphPatterns.Packed Roots)) (w : ℕ)
    (hF : ∀ A ∈ F, A.2.edges.Nonempty)
    {A : FiniteGraph 3} (hA : A ∈ basisAt F w) : A.2.edges.Nonempty :=
  FiniteGraph.forbiddenBasis_has_edges (finiteClass F) _
    (fun G hG => edgeless_admits F hF G.2 hG) hA

theorem basis_has_edges (F : Finset (RootedGraphPatterns.Packed Roots))
    (hF : ∀ A ∈ F, A.2.edges.Nonempty)
    {A : FiniteGraph 3} (hA : A ∈ basis F) : A.2.edges.Nonempty :=
  basisAt_has_edges F (sourceBound F) hF hA

end TuranUniversality.StructuralThree.OrdinaryRootElimination
