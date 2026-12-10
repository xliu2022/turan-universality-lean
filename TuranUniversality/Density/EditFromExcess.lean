module

public import TuranUniversality.Density.WeightedHomConvergence

@[expose] public section

/-! # Actual edge edits from excess edges and the extremal score

An upper bound on the target template score lets us control both directions
of editing from the original extra-edge subgraph. No equality of edge sets
or replacement of the original weighting is assumed.
-/

namespace TuranUniversality.RGraph

open scoped BigOperators symmDiff
open Filter

variable {V : Type*} [DecidableEq V] {r : ℕ}

theorem edgeSymmDifference_polynomial_eq_excess (G T : RGraph V r) (x : V → ℝ) :
    (G.edgeSymmDifference T).edgePolynomial x =
      T.edgePolynomial x - G.edgePolynomial x + 2 * (G.edgeDifference T).edgePolynomial x := by
  let f : Finset V → ℝ := fun e => ∏ v ∈ e, x v
  have hG := Finset.sum_inter_add_sum_sdiff G.edges T.edges f
  have hT := Finset.sum_inter_add_sum_sdiff T.edges G.edges f
  rw [Finset.inter_comm T.edges G.edges] at hT
  have hd : Disjoint (G.edges \ T.edges) (T.edges \ G.edges) := by
    apply Finset.disjoint_left.mpr
    intro e h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  change (∑ e ∈ G.edges ∆ T.edges, f e) = _
  rw [Finset.symmDiff_def, Finset.sum_union hd]
  change (∑ e ∈ G.edges \ T.edges, f e) + (∑ e ∈ T.edges \ G.edges, f e) =
    (∑ e ∈ T.edges, f e) - (∑ e ∈ G.edges, f e) + 2 * (∑ e ∈ G.edges \ T.edges, f e)
  linarith

theorem edgeSymmDifference_polynomial_le_excess (G T : RGraph V r) (x : V → ℝ)
    (B : ℝ) (hT : T.edgePolynomial x ≤ B) :
    (G.edgeSymmDifference T).edgePolynomial x ≤
      B - G.edgePolynomial x + 2 * (G.edgeDifference T).edgePolynomial x := by
  rw [edgeSymmDifference_polynomial_eq_excess]
  linarith

theorem edge_edit_tendsto_zero_of_excess {ι : Type*} {l : Filter ι}
    {V : ι → Type*} [∀ i, DecidableEq (V i)]
    (G T : ∀ i, RGraph (V i) r) (x : ∀ i, V i → ℝ)
    (hx : ∀ i v, 0 ≤ x i v) (B : ℝ) (hT : ∀ i, (T i).edgePolynomial (x i) ≤ B)
    (hG : Tendsto (fun i => (G i).edgePolynomial (x i)) l (nhds B))
    (hexcess : Tendsto (fun i => ((G i).edgeDifference (T i)).edgePolynomial (x i))
      l (nhds 0)) :
    Tendsto (fun i => ((G i).edgeSymmDifference (T i)).edgePolynomial (x i)) l (nhds 0) := by
  have hu' : Tendsto (fun i => B - (G i).edgePolynomial (x i) +
      2 * ((G i).edgeDifference (T i)).edgePolynomial (x i)) l (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := B)).sub hG).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hexcess)
  exact squeeze_zero (fun i => (G i |>.edgeSymmDifference (T i)).edgePolynomial_nonneg (hx i))
    (fun i => edgeSymmDifference_polynomial_le_excess (G i) (T i) (x i) B (hT i)) hu'

end TuranUniversality.RGraph
