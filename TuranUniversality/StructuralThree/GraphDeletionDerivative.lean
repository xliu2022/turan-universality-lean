module

public import TuranUniversality.Hypergraph.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section

/-! # The actual derivative and marginal along a graph deletion path

Only the actual finite edge set is used; the vertex type need not be finite.
The derivative and Euler identity permit signed base weights and arbitrary
real parameters. Nonnegative weights and a parameter in the unit interval
are needed only for the subgraph monotonicity statements.
-/

namespace TuranUniversality.StructuralThree.GraphDeletionDerivative

open scoped BigOperators

universe u

variable {V : Type u}

/-- Ambiguous vertices scale with `ρ`; all remaining vertices scale with `1 - ρ`. -/
def weights (amb : V → Prop) [DecidablePred amb] (x : V → ℝ) (ρ : ℝ) (v : V) : ℝ :=
  if amb v then ρ * x v else (1 - ρ) * x v

/-- The constant coordinate derivative of the deletion path. -/
def direction (amb : V → Prop) [DecidablePred amb] (x : V → ℝ) (v : V) : ℝ :=
  if amb v then x v else -x v

/-- The part of the coordinate derivative supported on ambiguous vertices. -/
def ambiguousDirection (amb : V → Prop) [DecidablePred amb] (x : V → ℝ) (v : V) : ℝ :=
  if amb v then x v else 0

theorem hasDerivAt_weights (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (v : V) :
    HasDerivAt (fun t => weights amb x t v) (direction amb x v) ρ := by
  by_cases hv : amb v
  · simpa only [weights, direction, ite_eq_left hv, one_mul] using
      (hasDerivAt_id' ρ).mul_const (x v)
  · simpa only [weights, direction, ite_eq_right hv, neg_one_mul] using
      (HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' ρ)).mul_const (x v)

theorem coordinate_euler (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (v : V) :
    (1 - ρ) * direction amb x v = ambiguousDirection amb x v - weights amb x ρ v := by
  by_cases hv : amb v <;> simp only [direction, ambiguousDirection, weights, hv, ite_true,
    ite_false] <;> ring

theorem weights_nonneg (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (hx : ∀ v, 0 ≤ x v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∀ v, 0 ≤ weights amb x ρ v := by
  intro v
  by_cases hv : amb v
  · simpa only [weights, ite_eq_left hv] using mul_nonneg hρ0 (hx v)
  · simpa only [weights, ite_eq_right hv] using mul_nonneg (sub_nonneg.mpr hρ1) (hx v)

theorem ambiguousDirection_nonneg (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) : ∀ v, 0 ≤ ambiguousDirection amb x v := by
  intro v
  by_cases hv : amb v <;> simp [ambiguousDirection, hv, hx v]

variable [DecidableEq V] {r : ℕ}

/-- The actual graph polynomial along the path. -/
def value (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) : ℝ := G.edgePolynomial (weights amb x ρ)

/-- The full derivative, with one differentiated incidence on every actual edge. -/
def slope (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) : ℝ :=
  ∑ e ∈ G.edges, ∑ v ∈ e, direction amb x v * ∏ j ∈ e.erase v, weights amb x ρ j

/-- The derivative incidences restricted to actual ambiguous vertices. -/
def marginal (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) : ℝ :=
  ∑ e ∈ G.edges, ∑ v ∈ e, ambiguousDirection amb x v *
    ∏ j ∈ e.erase v, weights amb x ρ j

theorem hasDerivAt_edgeProduct (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (e : Finset V) :
    HasDerivAt (fun t => ∏ v ∈ e, weights amb x t v)
      (∑ v ∈ e, direction amb x v * ∏ j ∈ e.erase v, weights amb x ρ j) ρ := by
  simpa only [smul_eq_mul, mul_comm] using
    HasDerivAt.fun_finsetProd (fun v (_hv : v ∈ e) => hasDerivAt_weights amb x ρ v)

theorem hasDerivAt_value (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) : HasDerivAt (value G amb x) (slope G amb x ρ) ρ := by
  exact HasDerivAt.fun_sum (fun e (_he : e ∈ G.edges) => hasDerivAt_edgeProduct amb x ρ e)

theorem deriv_value (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) : deriv (value G amb x) ρ = slope G amb x ρ :=
  (hasDerivAt_value G amb x ρ).deriv

theorem edge_euler_identity (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (e : Finset V) :
    (1 - ρ) * (∑ v ∈ e, direction amb x v * ∏ j ∈ e.erase v, weights amb x ρ j) =
      (∑ v ∈ e, ambiguousDirection amb x v * ∏ j ∈ e.erase v, weights amb x ρ j) -
        (e.card : ℝ) * ∏ v ∈ e, weights amb x ρ v := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ v ∈ e, ((ambiguousDirection amb x v * ∏ j ∈ e.erase v, weights amb x ρ j) -
        ∏ j ∈ e, weights amb x ρ j) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← mul_assoc, coordinate_euler, sub_mul, Finset.mul_prod_erase e _ hv]
    _ = _ := by rw [Finset.sum_sub_distrib]; simp

/-- The exact Euler identity on the actual uniform edge set. -/
theorem euler_identity (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) :
    (1 - ρ) * slope G amb x ρ = marginal G amb x ρ - (r : ℝ) * value G amb x ρ := by
  unfold slope marginal value RGraph.edgePolynomial
  rw [Finset.mul_sum]
  calc
    _ = ∑ e ∈ G.edges, ((∑ v ∈ e, ambiguousDirection amb x v *
        ∏ j ∈ e.erase v, weights amb x ρ j) - (r : ℝ) * ∏ v ∈ e, weights amb x ρ v) := by
      apply Finset.sum_congr rfl
      intro e he
      simpa only [G.uniform e he] using edge_euler_identity amb x ρ e
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem marginal_eq_deriv (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) :
    marginal G amb x ρ = (1 - ρ) * deriv (value G amb x) ρ + (r : ℝ) * value G amb x ρ := by
  rw [deriv_value]
  linarith only [euler_identity G amb x ρ]

theorem value_nonneg (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (hx : ∀ v, 0 ≤ x v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ value G amb x ρ := G.edgePolynomial_nonneg (weights_nonneg amb x ρ hx hρ0 hρ1)

theorem marginal_nonneg (G : RGraph V r) (amb : V → Prop) [DecidablePred amb]
    (x : V → ℝ) (ρ : ℝ) (hx : ∀ v, 0 ≤ x v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ marginal G amb x ρ := by
  apply Finset.sum_nonneg
  intro e _
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (ambiguousDirection_nonneg amb x hx v)
    (Finset.prod_nonneg fun j _ => weights_nonneg amb x ρ hx hρ0 hρ1 j)

theorem value_mono (G H : RGraph V r) (hsub : G.edges ⊆ H.edges)
    (amb : V → Prop) [DecidablePred amb] (x : V → ℝ) (ρ : ℝ)
    (hx : ∀ v, 0 ≤ x v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    value G amb x ρ ≤ value H amb x ρ :=
  G.edgePolynomial_mono H hsub (weights_nonneg amb x ρ hx hρ0 hρ1)

theorem marginal_mono (G H : RGraph V r) (hsub : G.edges ⊆ H.edges)
    (amb : V → Prop) [DecidablePred amb] (x : V → ℝ) (ρ : ℝ)
    (hx : ∀ v, 0 ≤ x v) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    marginal G amb x ρ ≤ marginal H amb x ρ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro e _ _
  apply Finset.sum_nonneg
  intro v _
  exact mul_nonneg (ambiguousDirection_nonneg amb x hx v)
    (Finset.prod_nonneg fun j _ => weights_nonneg amb x ρ hx hρ0 hρ1 j)

end TuranUniversality.StructuralThree.GraphDeletionDerivative
