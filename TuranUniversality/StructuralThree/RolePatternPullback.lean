module

public import TuranUniversality.Hypergraph.FiniteProfiles
public import TuranUniversality.StructuralThree.GraphEmbeddingTransport

/-! # Role graphs commute with genuine vertex embeddings -/

@[expose] public section

namespace TuranUniversality.FiniteRolePattern

variable {Roles V W : Type*} [DecidableEq Roles] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {r : ℕ}

theorem graph_pullback (P : FiniteRolePattern Roles r) (ρ : V → Roles) (f : W ↪ V) :
    (P.graph ρ).pullback f = P.graph (ρ ∘ f) := by
  ext e
  simp only [RGraph.mem_pullback,mem_graph,Finset.card_map,Finset.map_val,
    Multiset.map_map]
  tauto

end TuranUniversality.FiniteRolePattern
