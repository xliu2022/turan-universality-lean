module

public import TuranUniversality.Hypergraph.Restriction
public import TuranUniversality.Density.WeightedHomPushforward

/-! # Literal graph pullbacks compose along actual embeddings -/

@[expose] public section

namespace TuranUniversality.RGraph

universe u v w
variable {U : Type u} {V : Type v} {W : Type w}
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [DecidableEq W] {r : ℕ}

omit [Fintype V] in
theorem pullback_eq_inverseImage (G : RGraph W r) (f : U ↪ W) :
    G.pullback f = G.inverseImage f := by
  ext e
  simp only [mem_pullback,mem_inverseImage,Finset.map_eq_image]

theorem pullback_comp (G : RGraph W r) (f : V ↪ W) (g : U ↪ V) :
    (G.pullback f).pullback g = G.pullback (g.trans f) := by
  ext e
  simp only [mem_pullback,Finset.card_map,Finset.map_map]
  tauto

end TuranUniversality.RGraph
