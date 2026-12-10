module

public import TuranUniversality.StructuralThree.ActualExteriorQuadratic
public import TuranUniversality.StructuralThree.ActualShadowTriples
public import TuranUniversality.StructuralThree.QuadraticZeroPooling

@[expose] public section

/-! # A dimension-free obstruction bound in the original exterior

Pooling changes only exterior weights of the original graph.  The
resulting upper bound applies to literal zero-shadow triples in the
original vertex set, not to a template chosen separately after reduction.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualZeroPooling

open scoped BigOperators Classical
open ActualShadowKernel ActualExteriorQuadratic ActualShadowTriples

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]

def exterior (H : RGraph (Roots ⊕ Data) 3) : Finset Data :=
  Finset.univ.filter (fun a => a ∉ RootedGraphSplit.endpointData H)

@[simp] theorem mem_exterior (H : RGraph (Roots ⊕ Data) 3) (a : Data) :
    a ∈ exterior H ↔ a ∉ RootedGraphSplit.endpointData H := by simp [exterior]

theorem exterior_disjoint (H : RGraph (Roots ⊕ Data) 3) :
    Disjoint (exterior H) (RootedGraphSplit.endpointData H) := by
  exact Finset.disjoint_left.mpr (fun _ ha hb => (mem_exterior H _).mp ha hb)

omit [DecidableEq Roots] in
theorem mass_le_one (E : Finset Data) (z : Roots → ℝ) (fixed : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z fixed)) : (∑ a : ↥E, fixed a.val) ≤ 1 := by
  have hr : 0 ≤ ∑ r, z r := Finset.sum_nonneg (fun r _ => hp.1 (Sum.inl r))
  have ho : 0 ≤ ∑ a : Outside E, fixed a.val :=
    Finset.sum_nonneg (fun a _ => hp.1 (Sum.inr a.val))
  have hs := hp.2
  rw [Fintype.sum_sum_type] at hs
  change (∑ r, z r) + ∑ a, fixed a = 1 at hs
  rw [sum_split E] at hs
  linarith

omit [Fintype Data] in
theorem weightedZeroTriples_eq_twice_badTriple (H : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (hz : ∀ r, 0 < z r) (E : Finset Data) (fixed : Data → ℝ) :
    weightedZeroTriples H z E fixed = 2 * QuadraticZeroPooling.badTripleWeight
      (variableKernel H z E) (fun a => fixed a.val) := by
  let K := variableKernel H z E
  have hrow (b : ↥E) :
      (∑ a : ↥E, ∑ c : ↥E, if K b a = 0 ∧ K b c = 0 then
        K a c * fixed b.val * fixed a.val * fixed c.val else 0) =
      2 * (fixed b.val * QuadraticKernelTwins.bilinear K
        (QuadraticZeroPooling.restricted K (fun a => fixed a.val) b)
        (QuadraticZeroPooling.restricted K (fun a => fixed a.val) b)) := by
    calc
      _ = fixed b.val * (∑ a : ↥E, ∑ c : ↥E,
          QuadraticZeroPooling.restricted K (fun a => fixed a.val) b a * K a c *
          QuadraticZeroPooling.restricted K (fun a => fixed a.val) b c) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        by_cases ha : K b a = 0
        · by_cases hc : K b c = 0
          · simp [QuadraticZeroPooling.restricted,ha,hc]
            ring
          · simp [QuadraticZeroPooling.restricted,ha,hc]
        · simp [QuadraticZeroPooling.restricted,ha]
      _ = _ := by
        simp only [QuadraticKernelTwins.bilinear,LinearMap.smul_apply,smul_eq_mul,
          Matrix.toBilin'_apply]
        ring
  rw [weightedZeroTriples_eq_kernel H z hz]
  change (∑ b : ↥E, ∑ a : ↥E, ∑ c : ↥E, if K b a = 0 ∧ K b c = 0 then
    K a c * fixed b.val * fixed a.val * fixed c.val else 0) = _
  simp_rw [hrow]
  exact (Finset.mul_sum _ _ _).symm

/-- The actual weighted zero-triple obstruction is bounded by twice the
original score deficit, independently of the carrier size. -/
theorem weightedZeroTriples_le_deficit (H : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (hz : ∀ r, 0 < z r) (E : Finset Data)
    (hE : Disjoint E (RootedGraphSplit.endpointData H)) (fixed : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z fixed)) (F : ℝ)
    (hupper : ∀ w, ProbabilityWeights w → H.edgePolynomial w ≤ F) :
    weightedZeroTriples H z E fixed ≤ 2 * (F - H.edgePolynomial (Sum.elim z fixed)) := by
  have hbase : QuadraticKernelTwins.objective (fixedConstant H z E fixed)
      (variableLinear H z E fixed) (variableKernel H z E) (fun a => fixed a.val) =
      H.edgePolynomial (Sum.elim z fixed) := by
    rw [← objective_eq H z E hE,assemble_original]
  have hbad := QuadraticZeroPooling.badTripleWeight_le_deficit
    (fixedConstant H z E fixed) (variableLinear H z E fixed) (variableKernel H z E)
    (fun a b => kernel_symm H z a.val b.val) (fun a => kernel_diag H z a.val)
    (fun a => fixed a.val) (fun a => hp.1 (Sum.inr a.val)) F (by
      intro y hy hsum
      rw [← objective_eq H z E hE]
      exact hupper _ (probability E z fixed hp y hy hsum))
  rw [hbase] at hbad
  have hgap : 0 ≤ F - H.edgePolynomial (Sum.elim z fixed) := sub_nonneg.mpr (hupper _ hp)
  have hbad' := hbad.trans (mul_le_mul_of_nonneg_right (mass_le_one E z fixed hp) hgap)
  rw [one_mul] at hbad'
  rw [weightedZeroTriples_eq_twice_badTriple H z hz]
  exact mul_le_mul_of_nonneg_left hbad' (by norm_num)

/-- Literal nonadjacency fails transitivity only on a total weighted
triple set controlled by the original score deficit. -/
theorem nontransitiveMass_le_deficit (H : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (E : Finset Data) (hE : Disjoint E (RootedGraphSplit.endpointData H))
    (fixed : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z fixed))
    (δ : ℝ) (hδ : 0 < δ) (hroot : ∀ r, δ ≤ z r) (F : ℝ)
    (hupper : ∀ w, ProbabilityWeights w → H.edgePolynomial w ≤ F) :
    nontransitiveMass H E fixed ≤ 2 * (F - H.edgePolynomial (Sum.elim z fixed)) / δ := by
  have hz := fun r => hδ.trans_le (hroot r)
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm]
  exact (floor_mul_nontransitiveMass_le H z (fun r => (hz r).le) δ hroot E fixed
    (fun a => hp.1 (Sum.inr a))).trans
    (weightedZeroTriples_le_deficit H z hz E hE fixed hp F hupper)

end TuranUniversality.StructuralThree.ActualZeroPooling
