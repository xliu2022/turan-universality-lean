module

public import TuranUniversality.StructuralThree.PositiveInnerEndpoint
public import TuranUniversality.StructuralThree.InnerEndpoints

@[expose] public section

/-!
# Remove zero-weight inner edges before protected endpoint sampling

A vertex which has positive weight but whose incident inner edges all have
zero weight cannot reconstruct a strictly positive-weight private-partner
certificate. This restriction belongs to the auxiliary weighted witness
predicate, not to the manuscript's edge-positive forbidden patterns.  Removing all inner edges touching zero-weight vertices
leaves the exact edge polynomial unchanged and makes every endpoint of
the retained inner graph a *positive* endpoint.

This cleaning operation is a finite, explicit reduction.  It does not
change the outer graph, nor does it create forbidden positive patterns.
-/

namespace TuranUniversality.StructuralThree.PositiveInnerCleaning

universe u
variable {V : Type u} [DecidableEq V]

/-- Keep exactly the inner edges all of whose vertices have positive mass. -/
noncomputable def graph (J : RGraph V 3) (x : V → ℝ) : RGraph V 3 := by
  classical
  exact ⟨J.edges.filter (fun e => ∀ v ∈ e, 0 < x v),
    fun e he => J.uniform e (Finset.mem_filter.mp he).1⟩

@[simp] theorem mem_graph (J : RGraph V 3) (x : V → ℝ) (e : Finset V) :
    e ∈ (graph J x).edges ↔ e ∈ J.edges ∧ ∀ v ∈ e, 0 < x v := by
  classical
  simp [graph]

theorem graph_edges_subset (J : RGraph V 3) (x : V → ℝ) :
    (graph J x).edges ⊆ J.edges := by
  intro e he
  exact ((mem_graph J x e).mp he).1

/-- The supported inner-edge polynomial has exactly the old value. -/
theorem edgePolynomial_eq (J : RGraph V 3) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    (graph J x).edgePolynomial x = J.edgePolynomial x := by
  classical
  unfold RGraph.edgePolynomial
  change (∑ e ∈ J.edges.filter (fun e => ∀ v ∈ e, 0 < x v),
    ∏ v ∈ e, x v) = ∑ e ∈ J.edges, ∏ v ∈ e, x v
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hpos : ∀ v ∈ e, 0 < x v
  · simp only [ite_eq_left hpos]
  · have hz : ∏ v ∈ e, x v = 0 := by
      push Not at hpos
      obtain ⟨v, hv, hvle⟩ := hpos
      exact Finset.prod_eq_zero hv (le_antisymm hvle (hx v))
    simp only [ite_eq_right hpos, hz]

/-- Every endpoint of the cleaned graph has an old positive inner-edge
certificate, including two genuinely positive private partners. -/
theorem endpoint_has_positive_edge (J : RGraph V 3) (x : V → ℝ)
    {v : V} (hv : v ∈ InnerEndpoints.endpoints (graph J x)) :
    HasPositiveInnerEdge J x v := by
  obtain ⟨e, he, hve⟩ := (InnerEndpoints.mem_endpoints (graph J x) v).mp hv
  obtain ⟨hJ, hpos⟩ := (mem_graph J x e).mp he
  exact ⟨e, hJ, hve, hpos⟩

/-- The actual endpoint set shrinks and never acquires new vertices. -/
theorem endpoints_subset (J : RGraph V 3) (x : V → ℝ) :
    InnerEndpoints.endpoints (graph J x) ⊆ InnerEndpoints.endpoints J := by
  intro v hv
  obtain ⟨e, he, hve⟩ := (InnerEndpoints.mem_endpoints (graph J x) v).mp hv
  exact (InnerEndpoints.mem_endpoints J v).mpr ⟨e, graph_edges_subset J x he, hve⟩

/-- Re-cleaning an already positive-edge graph does nothing. -/
theorem graph_idempotent (J : RGraph V 3) (x : V → ℝ) :
    graph (graph J x) x = graph J x := by
  apply RGraph.ext
  ext e
  simp only [mem_graph]
  tauto

/-- The inner coefficient is unchanged if its normalization still uses
the same endpoint mass; the score identity above is the robust primitive
used before any further re-normalization. -/
theorem preserves_actual_inner_score (J : RGraph V 3) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    J.edgePolynomial x = (graph J x).edgePolynomial x :=
  (edgePolynomial_eq J x hx).symm

end TuranUniversality.StructuralThree.PositiveInnerCleaning
