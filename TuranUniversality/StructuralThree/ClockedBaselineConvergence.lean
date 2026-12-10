module

public import TuranUniversality.StructuralThree.ClockedMacroConvergence
public import TuranUniversality.StructuralThree.ReservoirPullbackEdit
public import TuranUniversality.Density.EditFromExcess

@[expose] public section

/-! # Original-role convergence and exact rounding from true extra edges

All weights and role classes below belong to the original carrier. The
input extra-edge subgraph is fixed by that role assignment. Its vanishing
implies both the actual edge edit and convergence to the unique fixed macro
proportions. A final rounding changes only a vanishing fraction of vertices.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters)

theorem Parameters.baseline_score_le {V : Type u} [Fintype V] [DecidableEq V]
    (ρ : V → p.Roots ⊕ p.PhysicalKinds) (x : V → ℝ) (hx : ProbabilityWeights x) :
    (p.baselinePattern.graph ρ).edgePolynomial x ≤ p.scalar.macroMaximum :=
  (SaturatedReservoirEdit.pattern_score_le p.scalar ρ x hx).trans
    (p.scalar.jointPhi_le_macroMaximum _ (pushforwardWeight_probability ρ x hx))

variable {V : ℕ → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, RGraph (V i) 3) (ρ : ∀ i, V i → p.Roots ⊕ p.PhysicalKinds)
  (x : ∀ i, V i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))
  (hscore : Tendsto (fun i => (G i).edgePolynomial (x i)) atTop (𝓝 p.scalar.macroMaximum))
  (hexcess : Tendsto (fun i => ((G i).edgeDifference (p.baselinePattern.graph (ρ i))).edgePolynomial (x i))
    atTop (𝓝 0))

include hx hscore hexcess in
theorem Parameters.baseline_edit_tendsto_of_excess :
    Tendsto (fun i => ((G i).edgeSymmDifference (p.baselinePattern.graph (ρ i))).edgePolynomial (x i))
      atTop (𝓝 0) :=
  RGraph.edge_edit_tendsto_zero_of_excess G (fun i => p.baselinePattern.graph (ρ i)) x
    (fun i => (hx i).1) p.scalar.macroMaximum
    (fun i => p.baseline_score_le (ρ i) (x i) (hx i)) hscore hexcess

include hx hscore hexcess in
theorem Parameters.baseline_weights_tendsto_of_excess :
    Tendsto (fun i => pushforwardWeight (ρ i) (x i)) atTop (𝓝 p.baselineWeight) := by
  apply p.macro_weights_tendsto _ (fun i => pushforwardWeight_probability (ρ i) (x i) (hx i))
  have hlo (i : ℕ) :
      (G i).edgePolynomial (x i) - 2 *
        ((G i).edgeDifference (p.baselinePattern.graph (ρ i))).edgePolynomial (x i) ≤
      p.scalar.jointPhi (pushforwardWeight (ρ i) (x i)) := by
    have hid := RGraph.edgeSymmDifference_polynomial_eq_excess
      (G i) (p.baselinePattern.graph (ρ i)) (x i)
    have hnonneg := ((G i).edgeSymmDifference (p.baselinePattern.graph (ρ i))).edgePolynomial_nonneg (hx i).1
    have hup := SaturatedReservoirEdit.pattern_score_le p.scalar (ρ i) (x i) (hx i)
    change (p.baselinePattern.graph (ρ i)).edgePolynomial (x i) ≤ _ at hup
    linarith
  have hhi (i : ℕ) := p.scalar.jointPhi_le_macroMaximum _
    (pushforwardWeight_probability (ρ i) (x i) (hx i))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hscore.sub (hexcess.const_mul 2)) tendsto_const_nhds hlo hhi

end TuranUniversality.StructuralThree.ClockedFixedParameters
