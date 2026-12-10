module

public import TuranUniversality.Density.NearMaxLinks
public import TuranUniversality.Hypergraph.Restriction
public import TuranUniversality.Density.EditDistance

@[expose] public section

/-! # Weighted deletion costs on an unchanged finite carrier -/

namespace TuranUniversality.RGraph

open scoped BigOperators Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {r : ℕ}

theorem edgePolynomial_le_vertex_cover_mass (G : RGraph V r)
    (A : Finset V) (hA : ∀ e ∈ G.edges,∃ v ∈ A,v ∈ e)
    (x : V → ℝ) (hx : ProbabilityWeights x) : G.edgePolynomial x ≤ ∑ v ∈ A,x v := by
  calc
    _ ≤ ∑ e ∈ G.edges,∑ v ∈ A,if v ∈ e then ∏ w ∈ e,x w else 0 := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨v,hv,hve⟩ := hA e he
      have h := Finset.single_le_sum
        (s := A) (f := fun v => if v ∈ e then ∏ w ∈ e,x w else 0)
        (fun v _ => by split; exact Finset.prod_nonneg fun w _ => hx.1 w; exact le_rfl) hv
      simpa only [ite_eq_left hve] using h
    _ = ∑ v ∈ A,x v*G.linkPolynomial x v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [linkPolynomial,Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with hv
      · exact (Finset.mul_prod_erase e x hv).symm
      · rfl
    _ ≤ ∑ v ∈ A,x v := Finset.sum_le_sum fun v _ => by
      simpa using mul_le_mul_of_nonneg_left (G.linkPolynomial_le_one x hx v) (hx.1 v)

theorem pullback_polynomial_eq_filtered (G : RGraph V r) (f : W ↪ V) (x : V → ℝ) :
    (G.pullback f).edgePolynomial (x ∘ f) =
      ∑ e ∈ G.edges.filter (fun e => ∀ v ∈ e,v ∈ Set.range f),∏ v ∈ e,x v := by
  unfold edgePolynomial
  calc
    _ = ∑ e ∈ (G.pullback f).edges,∏ v ∈ e.map f,x v := by
      simp only [Finset.prod_map,Function.comp_apply]
    _ = ∑ e ∈ (G.pullback f).edges.image (fun e => e.map f),∏ v ∈ e,x v := by
      rw [Finset.sum_image]
      exact fun a _ b _ h => Finset.map_injective f h
    _ = _ := by
      rw [G.pullback_edges_image f]
      apply Finset.sum_congr
      · ext e
        simp only [Finset.mem_filter]
      · intro e _
        rfl

theorem edgePolynomial_le_pullback_add_mass (G : RGraph V r) (f : W ↪ V)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ (G.pullback f).edgePolynomial (x ∘ f) +
      ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range f),x v := by
  let J : RGraph V r := {
    edges := G.edges.filter (fun e => ¬∀ v ∈ e,v ∈ Set.range f)
    uniform e he := G.uniform e (Finset.mem_filter.mp he).1 }
  have hcover : ∀ e ∈ J.edges,∃ v ∈ Finset.univ.filter (fun v => v ∉ Set.range f),v ∈ e := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    push Not at h
    obtain ⟨v,hv,hn⟩ := h
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ v,hn⟩,hv⟩
  have hbound := J.edgePolynomial_le_vertex_cover_mass _ hcover x hx
  have heq : (G.pullback f).edgePolynomial (x ∘ f)+J.edgePolynomial x = G.edgePolynomial x := by
    rw [pullback_polynomial_eq_filtered]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  linarith

omit [Fintype V] in
theorem edgeDifference_pullback (G H : RGraph V r) (f : W ↪ V) :
    (G.edgeDifference H).pullback f = (G.pullback f).edgeDifference (H.pullback f) := by
  ext e
  simp only [mem_pullback,edgeDifference,Finset.mem_sdiff]
  tauto

end TuranUniversality.RGraph
