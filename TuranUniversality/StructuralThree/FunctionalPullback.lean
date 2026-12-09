module

public import TuranUniversality.Density.HomomorphicClosure

@[expose] public section

/-!
# Pullback of a finite simple hypergraph along an arbitrary vertex map

The usual `RGraph.pullback` needs an embedding, whereas copying an outer row
uses a genuinely non-injective vertex map.  We explicitly test each r-subset
of the new vertex type and retain it precisely if its image is an old edge.

This is the graph-theoretic bridge for the positive-witness grammar.  In
particular, ordinary avoidance of the finite homomorphic-image closure is
preserved; this does NOT assert closure of arbitrary forbidden patterns with
negative or unguarded nonedge requirements.
-/

namespace TuranUniversality.RGraph

universe u v
variable {V : Type u} {W : Type v}
  [DecidableEq V] [DecidableEq W] [Fintype W] {r : ℕ}

/-- Pull back simple r-edges along a possibly non-injective map. -/
noncomputable def functionalPullback (G : RGraph V r) (f : W → V) : RGraph W r := by
  classical
  exact ⟨(Finset.univ.powersetCard r).filter
    (fun e => e.image f ∈ G.edges),
    fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩

@[simp] theorem mem_functionalPullback (G : RGraph V r) (f : W → V)
    (e : Finset W) :
    e ∈ (G.functionalPullback f).edges ↔ e.card = r ∧ e.image f ∈ G.edges := by
  classical
  simp [functionalPullback, Finset.mem_powersetCard]

/-- The collapsing map is an actual graph homomorphism. -/
theorem functionalPullback_isHom (G : RGraph V r) (f : W → V) :
    (G.functionalPullback f).IsHom G f := by
  intro e he
  exact ((G.mem_functionalPullback f e).mp he).2

/-- A positive forbidden pattern in the pulled-back graph yields one in G. -/
theorem homFree_functionalPullback {X : Type*} [DecidableEq X]
    (P : RGraph X r) (G : RGraph V r) (f : W → V)
    (h : P.HomFree G) : P.HomFree (G.functionalPullback f) := by
  rintro ⟨g, hg⟩
  exact h ⟨f ∘ g, (G.functionalPullback_isHom f).comp hg⟩

theorem familyHomFree_functionalPullback (F : Finset (FiniteGraph r))
    (G : RGraph V r) (f : W → V) (h : familyHomFree F G) :
    familyHomFree F (G.functionalPullback f) :=
  familyHomFree_of_hom F _ G (G.functionalPullback_isHom f) h

/-- The actual finite ordinary forbidden family may be the homomorphic
image closure, not merely a list of syntactically labelled witnesses. -/
theorem familyFree_homomorphicClosure_functionalPullback
    (F : Finset (FiniteGraph r)) (G : RGraph V r) (f : W → V)
    (h : familyFree (homomorphicClosure F) G) :
    familyFree (homomorphicClosure F) (G.functionalPullback f) := by
  apply (familyFree_homomorphicClosure_iff F _).2
  exact familyHomFree_functionalPullback F G f
    ((familyFree_homomorphicClosure_iff F G).1 h)

/-- On any set of vertices fixed pointwise by f, no edge changes. -/
theorem functionalPullback_fixed_edge_iff (G : RGraph V r)
    (f : V → V) [Fintype V] (e : Finset V)
    (hfix : ∀ v ∈ e, f v = v) :
    e ∈ (G.functionalPullback f).edges ↔ e ∈ G.edges := by
  have himage : e.image f = e := by
    calc
      e.image f = e.image id := Finset.image_congr (fun v hv => hfix v hv)
      _ = e := Finset.image_id
  rw [G.mem_functionalPullback f e, himage]
  exact ⟨fun h => h.2, fun he => ⟨G.uniform e he, he⟩⟩

end TuranUniversality.RGraph
