module

public import TuranUniversality.Density.WeightedHomCoupling

@[expose] public section

/-!
# Actual weighted loss from deleted hyperedges

The loss is the edge polynomial of the existing edge-difference graph. Its
decomposition is exact for signed weights in every uniformity. Nonnegativity
and equality conclusions require signs only on vertices of the relevant edges;
isolated vertices and the size of the ambient carrier play no role.
-/

namespace TuranUniversality.RGraph

open scoped BigOperators

universe u

variable {V : Type u} [DecidableEq V] {r : ℕ}

/-- The weight of edges of `G` that are absent from `H`, on the same carrier. -/
def missingEdgeWeight (G H : RGraph V r) (x : V → ℝ) : ℝ :=
  (G.edgeDifference H).edgePolynomial x

theorem missingEdgeWeight_eq_sum (G H : RGraph V r) (x : V → ℝ) :
    G.missingEdgeWeight H x = ∑ e ∈ G.edges \ H.edges, ∏ v ∈ e, x v := rfl

theorem missingEdgeWeight_eq_sub (G H : RGraph V r) (h : H.edges ⊆ G.edges)
    (x : V → ℝ) :
    G.missingEdgeWeight H x = G.edgePolynomial x - H.edgePolynomial x :=
  G.edgeDifference_polynomial H h x

theorem edgePolynomial_eq_add_missingEdgeWeight (G H : RGraph V r)
    (h : H.edges ⊆ G.edges) (x : V → ℝ) :
    G.edgePolynomial x = H.edgePolynomial x + G.missingEdgeWeight H x := by
  rw [G.missingEdgeWeight_eq_sub H h]
  ring

theorem edgePolynomial_eq_sub_missingEdgeWeight (G H : RGraph V r)
    (h : H.edges ⊆ G.edges) (x : V → ℝ) :
    H.edgePolynomial x = G.edgePolynomial x - G.missingEdgeWeight H x := by
  rw [G.missingEdgeWeight_eq_sub H h]
  ring

theorem missingEdgeWeight_nonneg_on_edges (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ e ∈ G.edges, ∀ v ∈ e, 0 ≤ x v) : 0 ≤ G.missingEdgeWeight H x := by
  exact Finset.sum_nonneg fun e he =>
    Finset.prod_nonneg fun v hv => hx e (Finset.mem_sdiff.mp he).1 v hv

theorem missingEdgeWeight_nonneg (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) : 0 ≤ G.missingEdgeWeight H x :=
  (G.edgeDifference H).edgePolynomial_nonneg hx

/-- The existing polynomial monotonicity also holds with signs assumed only
on the host's edge vertices. -/
theorem edgePolynomial_le_of_subset_on_edges (G H : RGraph V r)
    (h : H.edges ⊆ G.edges) (x : V → ℝ)
    (hx : ∀ e ∈ G.edges, ∀ v ∈ e, 0 ≤ x v) :
    H.edgePolynomial x ≤ G.edgePolynomial x := by
  rw [G.edgePolynomial_eq_add_missingEdgeWeight H h]
  exact le_add_of_nonneg_right (G.missingEdgeWeight_nonneg_on_edges H x hx)

/-- Adding host edges can only increase the missing-edge loss. -/
theorem missingEdgeWeight_mono_left (G K H : RGraph V r) (h : G.edges ⊆ K.edges)
    (x : V → ℝ) (hx : ∀ e ∈ K.edges, ∀ v ∈ e, 0 ≤ x v) :
    G.missingEdgeWeight H x ≤ K.missingEdgeWeight H x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp he).1, (Finset.mem_sdiff.mp he).2⟩
  · intro e he _
    exact Finset.prod_nonneg fun v hv => hx e (Finset.mem_sdiff.mp he).1 v hv

/-- Retaining more edges can only decrease the missing-edge loss. -/
theorem missingEdgeWeight_antitone_right (G H K : RGraph V r) (h : H.edges ⊆ K.edges)
    (x : V → ℝ) (hx : ∀ e ∈ G.edges, ∀ v ∈ e, 0 ≤ x v) :
    G.missingEdgeWeight K x ≤ G.missingEdgeWeight H x := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1,
      fun heH => (Finset.mem_sdiff.mp he).2 (h heH)⟩
  · intro e he _
    exact Finset.prod_nonneg fun v hv => hx e (Finset.mem_sdiff.mp he).1 v hv

/-- Every genuinely missing edge has positive weight when its vertices do. -/
theorem missingEdgeWeight_pos (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ e ∈ G.edges \ H.edges, ∀ v ∈ e, 0 < x v)
    (hmissing : (G.edges \ H.edges).Nonempty) : 0 < G.missingEdgeWeight H x :=
  Finset.sum_pos (fun e he => Finset.prod_pos fun v hv => hx e he v hv) hmissing

/-- Strict positivity is needed only on vertices of missing edges. This also
covers uniformity zero, where the product on an empty edge is one. -/
theorem missingEdgeWeight_eq_zero_iff (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ e ∈ G.edges \ H.edges, ∀ v ∈ e, 0 < x v) :
    G.missingEdgeWeight H x = 0 ↔ G.edges ⊆ H.edges := by
  constructor
  · intro hzero e he
    by_contra hn
    have hpos := G.missingEdgeWeight_pos H x hx ⟨e, Finset.mem_sdiff.mpr ⟨he, hn⟩⟩
    linarith
  · intro hsub
    rw [missingEdgeWeight_eq_sum, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    exact Finset.sum_empty

/-- Under edge containment, equality at a positive weighting forces equality
of the actual edge sets; weights at isolated vertices are unrestricted. -/
theorem edges_eq_of_edgePolynomial_eq (G H : RGraph V r) (h : H.edges ⊆ G.edges)
    (x : V → ℝ) (hx : ∀ e ∈ G.edges, ∀ v ∈ e, 0 < x v)
    (heq : G.edgePolynomial x = H.edgePolynomial x) : G.edges = H.edges := by
  have hzero : G.missingEdgeWeight H x = 0 := by
    rw [G.missingEdgeWeight_eq_sub H h x, heq, sub_self]
  apply Finset.Subset.antisymm _ h
  exact (G.missingEdgeWeight_eq_zero_iff H x
    (fun e he v hv => hx e (Finset.mem_sdiff.mp he).1 v hv)).mp hzero

theorem eq_of_edgePolynomial_eq (G H : RGraph V r) (h : H.edges ⊆ G.edges)
    (x : V → ℝ) (hx : ∀ e ∈ G.edges, ∀ v ∈ e, 0 < x v)
    (heq : G.edgePolynomial x = H.edgePolynomial x) : G = H :=
  RGraph.ext (G.edges_eq_of_edgePolynomial_eq H h x hx heq)

end TuranUniversality.RGraph
