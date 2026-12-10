module

public import TuranUniversality.StructuralThree.FiniteReservoirModel
public import TuranUniversality.StructuralThree.MacroMaximum

@[expose] public section

/-! # A strict upper bound from a positive root coordinate

The finite reservoir graphs approach the macro polynomial while keeping
each root weight unchanged. A simple three-graph loses the probability
of sampling any fixed vertex three times. This yields a uniform missing
cube, and hence a strict density upper bound at a positive macro root.
-/

namespace TuranUniversality.StructuralThree.ReservoirMacroUpper

open scoped BigOperators Topology
open Weighted Filter FiniteReservoirModel

universe u v w

theorem graph_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : RGraph V 3) (x : V → ℝ) (hx : ProbabilityWeights x) (a : V) :
    6*G.edgePolynomial x ≤ 1-(x a)^3 := by
  have hG : G.edgePolynomial x ≤ elementary Finset.univ x 3 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, G.uniform e he⟩
    · exact fun e _ _ => Finset.prod_nonneg (fun v _ => hx.1 v)
  have hidentity := elementary_third_identity Finset.univ x
  simp only [hx.2, one_pow, mul_one] at hidentity
  have h32 : (∑ v, (x v)^3) ≤ ∑ v, (x v)^2 := by
    apply Finset.sum_le_sum
    intro v _
    have hv := mul_le_mul_of_nonneg_left (hx.apply_le_one v) (sq_nonneg (x v))
    nlinarith only [hv]
  have ha : (x a)^3 ≤ ∑ v, (x v)^3 :=
    Finset.single_le_sum (fun v _ => pow_nonneg (hx.1 v) 3) (Finset.mem_univ a)
  linarith

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- This bound uses the actual finite reservoir construction and holds
for every scalar probability point, without any grammar assumption. -/
theorem phi_bound (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ)
    (y : Kinds → ℝ) (hp : ProbabilityWeights (Sum.elim z y)) (r : Roots) :
    6*S.phi z y ≤ 1-(z r)^3 := by
  have hlim := (tendsto_const_nhds (x := (6:ℝ))).mul (score_tendsto S z y)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => graph_bound (graph S (n+1)) _
    (probability (n+1) (Nat.succ_pos n) z y hp) (Sum.inl r)

end TuranUniversality.StructuralThree.ReservoirMacroUpper
