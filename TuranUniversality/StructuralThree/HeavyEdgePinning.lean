module

public import TuranUniversality.StructuralThree.PolynomialEdgeIdentification
public import TuranUniversality.Density.EditDistance

/-! # A small actual edge edit fixes every edge on heavy named vertices -/

@[expose] public section

namespace TuranUniversality.RGraph

open scoped BigOperators symmDiff

set_option backward.isDefEq.respectTransparency false

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [Fintype W] [DecidableEq W] {r : ℕ}

theorem pullback_eq_of_edit_lt (G H : RGraph V r) (f : W ↪ V)
    (x : V → ℝ) (hx : ∀ v,0 ≤ x v) (η : ℝ) (hη : 0 ≤ η)
    (hheavy : ∀ w,η ≤ x (f w))
    (hsmall : (G.edgeSymmDifference H).edgePolynomial x < η^r) :
    G.pullback f = H.pullback f := by
  have hs (e : Finset W) (he : e.card = r) :
      e.image f ∉ (G.edgeSymmDifference H).edges := by
    intro hbad
    have hp : η^r ≤ ∏ v ∈ e.image f,x v := by
      calc
        η^r = ∏ v ∈ e.image f,η := by
          rw [Finset.prod_const,Finset.card_image_of_injective _ f.injective,he]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hη) (by
          intro v hv
          obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
          exact hheavy w)
    have hm : (∏ v ∈ e.image f,x v) ≤ (G.edgeSymmDifference H).edgePolynomial x := by
      change (∏ v ∈ e.image f,x v) ≤ ∑ q ∈ (G.edgeSymmDifference H).edges,∏ v ∈ q,x v
      exact Finset.single_le_sum (f := fun q : Finset V => ∏ v ∈ q,x v)
        (fun q _ => Finset.prod_nonneg fun v _ => hx v) hbad
    exact (not_lt_of_ge (hp.trans hm)) hsmall
  apply RGraph.ext
  ext e
  rw [G.mem_pullback,H.mem_pullback]
  simp only [Finset.map_eq_image]
  by_cases he : e.card = r
  · have hh := hs e he
    simp only [edgeSymmDifference,Finset.mem_symmDiff] at hh
    simp only [he,true_and]
    tauto
  · simp only [he,false_and]

end TuranUniversality.RGraph
