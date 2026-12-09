module

public import TuranUniversality.Hypergraph.Clique

/-!
# Exact transversals and the four-vertex three-uniform clique

An exact transversal meets every edge in exactly one vertex.  Sets, rather
than finite subsets of the ambient vertex type, allow this condition to be
applied directly to a fibre of a homomorphism.  A pair-covering graph can have
at most one vertex in an exact transversal.  If every vertex is omitted by
some edge and there is an edge, this is impossible.  This proves the needed
property of the actual graph `RGraph.clique (Fin 4) 3`.
-/

@[expose] public section

namespace TuranUniversality.RGraph

universe u
variable {V : Type u} [DecidableEq V] {r : ℕ}

/-- A set meets each edge in exactly one vertex. -/
def IsExactTransversal (G : RGraph V r) (T : Set V) : Prop :=
  ∀ e ∈ G.edges, ∃! v, v ∈ e ∧ v ∈ T

/-- The actual edge system admits no exact transversal. -/
def NoExactTransversal (G : RGraph V r) : Prop :=
  ¬ ∃ T : Set V, G.IsExactTransversal T

theorem NoExactTransversal.edges_nonempty {G : RGraph V r}
    (hG : G.NoExactTransversal) : G.edges.Nonempty := by
  by_contra hne
  apply hG
  refine ⟨∅, ?_⟩
  intro e he
  exact (hne ⟨e, he⟩).elim

/-- Pair coverage forces any exact transversal to contain at most one vertex. -/
theorem IsExactTransversal.subsingleton {G : RGraph V r} {T : Set V}
    (hT : G.IsExactTransversal T) (hcover : G.CoversPairs) : T.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨e, he, hae, hbe⟩ := hcover a b hab
  obtain ⟨v, _, huniq⟩ := hT e he
  exact hab ((huniq a ⟨hae, ha⟩).trans (huniq b ⟨hbe, hb⟩).symm)

/-- A pair-covering nonempty edge system whose common edge intersection is
empty has no exact transversal. -/
theorem noExactTransversal_of_coversPairs {G : RGraph V r}
    (hcover : G.CoversPairs) (hne : G.edges.Nonempty)
    (havoid : ∀ v, ∃ e ∈ G.edges, v ∉ e) : G.NoExactTransversal := by
  rintro ⟨T, hT⟩
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hv, _⟩ := hT e he
  obtain ⟨d, hd, hvd⟩ := havoid v
  obtain ⟨w, hw, _⟩ := hT d hd
  exact hvd ((hT.subsingleton hcover hv.2 hw.2).symm ▸ hw.1)

theorem clique_four_noExactTransversal :
    (clique (Fin 4) 3).NoExactTransversal := by
  apply noExactTransversal_of_coversPairs
  · exact clique_coversPairs (by omega) (by simp)
  · refine ⟨Finset.univ.erase (0 : Fin 4), ?_⟩
    simp
  · intro v
    refine ⟨Finset.univ.erase v, ?_, by simp⟩
    simp

/-- Every vertex of the four-vertex three-uniform clique lies in an edge. -/
theorem clique_four_incident (v : Fin 4) :
    ∃ e ∈ (clique (Fin 4) 3).edges, v ∈ e := by
  obtain ⟨e, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({v} : Finset (Fin 4)))
    (by simp : ({v} : Finset (Fin 4)).card ≤ 3)
    (by simp : 3 ≤ (Finset.univ : Finset (Fin 4)).card)
  exact ⟨e, (mem_clique e).mpr hcard, hsub (by simp)⟩

end TuranUniversality.RGraph
