module

public import TuranUniversality.StructuralThree.ProtectedPayload
public import TuranUniversality.StructuralThree.FiniteCloneLaw

@[expose] public section

/-! # The actual union of outer edges and the retained inner graph

An outer edge meets the endpoint set at most once. An inner edge lies wholly
in that set. For uniformity at least two these edge sets are disjoint, so their
sum of polynomials is precisely the polynomial of their actual union graph.
This connects the cloning identities to the score of one finite hypergraph.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ProtectedPayloadGraph

universe u
variable {V : Type u} [DecidableEq V] {r : ℕ}

/-- The graph on the original carrier containing both actual edge sets. -/
def union (G J : RGraph V r) : RGraph V r where
  edges := G.edges ∪ J.edges
  uniform e he := by
    rcases Finset.mem_union.mp he with hG | hJ
    · exact G.uniform e hG
    · exact J.uniform e hJ

@[simp] theorem union_edges (G J : RGraph V r) :
    (union G J).edges = G.edges ∪ J.edges := rfl

@[simp] theorem mem_union_edges (G J : RGraph V r) (e : Finset V) :
    e ∈ (union G J).edges ↔ e ∈ G.edges ∨ e ∈ J.edges := Finset.mem_union

theorem edgePolynomial_union (G J : RGraph V r) (hdisj : Disjoint G.edges J.edges)
    (x : V → ℝ) :
    (union G J).edgePolynomial x = G.edgePolynomial x + J.edgePolynomial x := by
  exact Finset.sum_union hdisj

/-- Guard independence of the endpoint set prevents overlap between outer and
inner edges. No condition on the weights is needed for this edge-set fact. -/
theorem outer_inner_disjoint (G J : RGraph V r) (U : Finset V)
    (hr : 2 ≤ r) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) : Disjoint G.edges J.edges := by
  apply Finset.disjoint_left.mpr
  intro e heG heJ
  have hsmall : e.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    exact hG e heG a ha (hJ e heJ ha) b hb (hJ e heJ hb))
  have hcard := G.uniform e heG
  omega

theorem actual_edgePolynomial (G J : RGraph V 3) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (x : V → ℝ) :
    (union G J).edgePolynomial x = G.edgePolynomial x + J.edgePolynomial x :=
  edgePolynomial_union G J (outer_inner_disjoint G J U (by decide) hG hJ) x

variable [Fintype V]

/-- The actual full graph score equals the fixed-coefficient decorated score
before the endpoint-selection operation. -/
theorem actual_score_factorization (G J : RGraph V 3) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (x : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) :
    (union G J).edgePolynomial x = G.edgePolynomial x +
      innerCoefficient J U x * (RandomClone.mass x U) ^ 3 := by
  rw [actual_edgePolynomial G J U hG hJ x, RandomClone.actual_inner_factorization J U hJ x hx]

/-- Averaging the pooled outer rows, while carrying the original inner graph as
a decoration, exactly conserves the polynomial of the actual union graph. -/
theorem expected_actual_score (G J : RGraph V 3) (x : V → ℝ) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : RandomClone.mass x U ≠ 0) :
    (∑ u ∈ U, x u / RandomClone.mass x U *
      (G.edgePolynomial (RandomClone.weights x U u) +
        innerCoefficient J U x * (RandomClone.weights x U u u) ^ 3)) =
          (union G J).edgePolynomial x := by
  rw [RandomClone.expected_score_with_inner G J x U hG hJ hx ha,
    actual_edgePolynomial G J U hG hJ x]

theorem endpointLaw_expected_actual_score (G J : RGraph V 3) (x : V → ℝ) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < RandomClone.mass x U) :
    (RandomClone.endpointLaw x U hx ha).expect (fun u =>
      G.edgePolynomial (RandomClone.weights x U u) +
        innerCoefficient J U x * (RandomClone.weights x U u u) ^ 3) =
          (union G J).edgePolynomial x := by
  rw [RandomClone.endpointLaw_expect]
  exact expected_actual_score G J x U hG hJ hx (ne_of_gt ha)

/-- The whole fixed inner graph, rather than a quotient of it, occurs in each
decoration in this law. The outer carrier alone is coarsened. -/
theorem endpointLaw_expected_payload_score (G J : RGraph V 3) (x : V → ℝ) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (RandomClone.endpointLaw x U hx ha).expect (fun u =>
      ProtectedPayload.coarseScore G (ProtectedPayload.ofInnerGraph J U x hx ha) u
        (RandomClone.weights x U u)) = (union G J).edgePolynomial x := by
  calc
    _ = ∑ u ∈ U, x u / RandomClone.mass x U *
        ProtectedPayload.coarseScore G (ProtectedPayload.ofInnerGraph J U x hx ha) u
          (RandomClone.weights x U u) :=
      RandomClone.endpointLaw_expect x U hx ha _
    _ = G.edgePolynomial x + J.edgePolynomial x :=
      RandomClone.expected_score_with_payload G J x U hG hJ hx ha
    _ = _ := (actual_edgePolynomial G J U hG hJ x).symm

end TuranUniversality.StructuralThree.ProtectedPayloadGraph
