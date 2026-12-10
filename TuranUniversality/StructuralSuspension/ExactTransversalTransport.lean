module

public import TuranUniversality.StructuralSuspension.ExactTransversal
public import TuranUniversality.Hypergraph.Relabel

@[expose] public section

/-! # Exact transversals pull back along actual graph homomorphisms -/

namespace TuranUniversality.RGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  {r : ℕ} {G : RGraph V r} {H : RGraph W r}

theorem IsExactTransversal.preimage_hom {T : Set W}
    (hT : H.IsExactTransversal T) {f : V → W} (hf : G.IsHom H f) :
    G.IsExactTransversal (f ⁻¹' T) := by
  intro e he
  obtain ⟨w,hw,huniq⟩ := hT (e.image f) (hf e he)
  obtain ⟨v,hve,rfl⟩ := Finset.mem_image.mp hw.1
  refine ⟨v,⟨hve,hw.2⟩,?_⟩
  intro a ha
  exact hf.injOn_edge he ha.1 hve
    (huniq (f a) ⟨Finset.mem_image.mpr ⟨a,ha.1,rfl⟩,ha.2⟩)

theorem NoExactTransversal.of_hom (hG : G.NoExactTransversal)
    {f : V → W} (hf : G.IsHom H f) : H.NoExactTransversal := by
  rintro ⟨T,hT⟩
  exact hG ⟨f ⁻¹' T,hT.preimage_hom hf⟩

theorem NoExactTransversal.pullback_equiv [Fintype W]
    (hG : G.NoExactTransversal) (e : W ≃ V) :
    (G.pullback e.toEmbedding).NoExactTransversal :=
  hG.of_hom (G.pullback_equiv_inverse e).2

end TuranUniversality.RGraph
