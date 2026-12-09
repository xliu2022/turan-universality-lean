module

public import TuranUniversality.StructuralThree.InnerNormalization
public import TuranUniversality.StructuralThree.RandomClonePolynomial
public import TuranUniversality.Uniformity.MassOptimization

@[expose] public section

/-! # Retaining an actual normalized inner hypergraph

The decoration contains the original three-graph and a probability weighting
on its original carrier. Only its total mass is changed by coarse operations.
Its coefficient is the actual edge polynomial at those normalized weights;
it is not replaced by a Lagrangian or by a new extremal graph.

The cloning identities below start with actual outer and inner edge sets.
They identify the coarse cubic coefficient by exact normalization, including
a separate zero-mass identity. No global bound on the inner Lagrangian is used.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree

universe u v

/-- An entire normalized inner graph, carried unchanged by a coarse position. -/
structure ProtectedPayload (Data : Type u) [DecidableEq Data] [Fintype Data] where
  graph : RGraph Data 3
  weights : Data → ℝ
  probability : ProbabilityWeights weights

namespace ProtectedPayload

variable {Data : Type u} [DecidableEq Data] [Fintype Data]

/-- The actual normalized unordered inner coefficient. -/
def coefficient (D : ProtectedPayload Data) : ℝ := D.graph.edgePolynomial D.weights

/-- The contribution at total mass `a`. -/
def contribution (D : ProtectedPayload Data) (a : ℝ) : ℝ := D.coefficient * a ^ 3

theorem coefficient_nonneg (D : ProtectedPayload Data) : 0 ≤ D.coefficient :=
  D.graph.edgePolynomial_nonneg D.probability.1

theorem contribution_nonneg (D : ProtectedPayload Data) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ D.contribution a := mul_nonneg D.coefficient_nonneg (pow_nonneg ha 3)

/-- Scaling preserves the carrier, every edge, and every normalized vertex weight. -/
theorem scaled_edgePolynomial (D : ProtectedPayload Data) (a : ℝ) :
    D.graph.edgePolynomial (fun v => a * D.weights v) = D.contribution a := by
  rw [D.graph.edgePolynomial_scale]
  exact mul_comm _ _

theorem scaled_mass (D : ProtectedPayload Data) (a : ℝ) :
    ∑ v, a * D.weights v = a := by
  rw [← Finset.mul_sum, D.probability.2, mul_one]

/-- Construct the decoration from the given inner graph and its actual weights. -/
noncomputable def ofInnerGraph (J : RGraph Data 3) (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) : ProtectedPayload Data where
  graph := J
  weights := innerWeights U x
  probability := innerWeights_probability U x hx ha

@[simp] theorem ofInnerGraph_graph (J : RGraph Data 3) (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (ofInnerGraph J U x hx ha).graph = J := rfl

@[simp] theorem ofInnerGraph_weights (J : RGraph Data 3) (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (ofInnerGraph J U x hx ha).weights = innerWeights U x := rfl

@[simp] theorem ofInnerGraph_coefficient (J : RGraph Data 3) (U : Finset Data)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (ofInnerGraph J U x hx ha).coefficient = innerCoefficient J U x := rfl

/-- Exact identification with the original inner score, not an upper envelope. -/
theorem ofInnerGraph_contribution (J : RGraph Data 3) (U : Finset Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (ofInnerGraph J U x hx ha).contribution (innerMass U x) = J.edgePolynomial x := by
  exact (edgePolynomial_three_eq_innerCoefficient_mul J U hJ x hx).symm

variable {V : Type v} [DecidableEq V]

/-- The graph and normalized weights in `D` are independent of the sampled endpoint. -/
def coarseScore {r : ℕ} (G : RGraph V r) (D : ProtectedPayload Data)
    (u : V) (x : V → ℝ) : ℝ := G.edgePolynomial x + D.contribution (x u)

theorem expected_coarse_score {r : ℕ} (G : RGraph V r) (D : ProtectedPayload Data)
    (x : V → ℝ) (U : Finset V) (hG : RandomClone.AtMostOne G U)
    (ha : RandomClone.mass x U ≠ 0) :
    (∑ u ∈ U, x u / RandomClone.mass x U *
      coarseScore G D u (RandomClone.weights x U u)) =
        G.edgePolynomial x + D.contribution (RandomClone.mass x U) := by
  calc
    _ = ∑ u ∈ U, x u / RandomClone.mass x U *
        (G.edgePolynomial (RandomClone.weights x U u) +
          D.coefficient * (RandomClone.mass (RandomClone.weights x U u) U) ^ 3) := by
      apply Finset.sum_congr rfl
      intro u hu
      simp only [coarseScore, contribution, RandomClone.weights_self x U u hu,
        RandomClone.mass_weights x U u hu]
    _ = _ := RandomClone.expected_total_score G x U hG ha D.coefficient

end ProtectedPayload

namespace RandomClone

variable {V : Type u} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
/-- Coarse mass and the established normalization API use the same actual sum. -/
theorem mass_eq_innerMass (x : V → ℝ) (U : Finset V) : mass x U = innerMass U x := rfl

/-- Actual inner edges have exactly the coefficient used by the decorated process. -/
theorem actual_inner_factorization (J : RGraph V 3) (U : Finset V)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) :
    J.edgePolynomial x = innerCoefficient J U x * (mass x U) ^ 3 :=
  edgePolynomial_three_eq_innerCoefficient_mul J U hJ x hx

theorem actual_inner_eq_zero_of_mass_zero (J : RGraph V 3) (U : Finset V)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v)
    (ha : mass x U = 0) : J.edgePolynomial x = 0 := by
  rw [actual_inner_factorization J U hJ x hx, ha, zero_pow (by decide : 3 ≠ 0), mul_zero]

/-- Cloning plus the retained inner graph preserves the full original score in
expectation. The cubic uses the current normalized coefficient of `J`. -/
theorem expected_score_with_inner (G J : RGraph V 3) (x : V → ℝ) (U : Finset V)
    (hG : AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : mass x U ≠ 0) :
    (∑ u ∈ U, x u / mass x U *
      (G.edgePolynomial (weights x U u) +
        innerCoefficient J U x * (weights x U u u) ^ 3)) =
          G.edgePolynomial x + J.edgePolynomial x := by
  calc
    _ = ∑ u ∈ U, x u / mass x U *
        (G.edgePolynomial (weights x U u) +
          innerCoefficient J U x * (mass (weights x U u) U) ^ 3) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [weights_self x U u hu, mass_weights x U u hu]
    _ = G.edgePolynomial x + innerCoefficient J U x * (mass x U) ^ 3 :=
      expected_total_score G x U hG ha (innerCoefficient J U x)
    _ = _ := by rw [← actual_inner_factorization J U hJ x hx]

/-- The version carrying the whole original graph and its normalized weights as
an explicit decoration. Its coefficient is fixed before the random endpoint choice. -/
theorem expected_score_with_payload (G J : RGraph V 3) (x : V → ℝ) (U : Finset V)
    (hG : AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    (∑ u ∈ U, x u / mass x U *
      ProtectedPayload.coarseScore G (ProtectedPayload.ofInnerGraph J U x hx ha) u
        (weights x U u)) = G.edgePolynomial x + J.edgePolynomial x := by
  rw [ProtectedPayload.expected_coarse_score G (ProtectedPayload.ofInnerGraph J U x hx ha)
    x U hG (ne_of_gt ha)]
  rw [mass_eq_innerMass, ProtectedPayload.ofInnerGraph_contribution J U hJ x hx ha]

end RandomClone

end TuranUniversality.StructuralThree
