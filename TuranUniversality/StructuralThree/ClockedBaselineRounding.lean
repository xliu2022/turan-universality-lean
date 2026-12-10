module

public import TuranUniversality.StructuralThree.ClockedBaselineConvergence

@[expose] public section

/-! # Exact fixed baseline class sizes on the original vertices -/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density Filter PartitionRounding
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

private theorem uniform_role_weight {n : ℕ} {A : Type*} [DecidableEq A]
    (ρ : Fin n → A) (a : A) :
    pushforwardWeight ρ (fun _ => (n : ℝ)⁻¹) a = (fiberSize ρ a : ℝ) / n := by
  simp [pushforwardWeight,Fintype.card_subtype,fiberSize,div_eq_mul_inv]

/-- A genuine original-role excess estimate yields the prescribed balanced
integer counts, with an actual vanishing edge edit on the same vertices. -/
theorem Parameters.baseline_round_of_excess (p : Parameters)
    (n : ℕ → ℕ) (G : ∀ i, RGraph (Fin (n i)) 3)
    (ρ : ∀ i, Fin (n i) → p.Roots ⊕ p.PhysicalKinds)
    (hn : ∀ i, 0 < n i) (hsize : Tendsto n atTop atTop)
    (hscore : Tendsto (fun i => (G i).edgePolynomial (fun _ => (n i : ℝ)⁻¹))
      atTop (𝓝 p.scalar.macroMaximum))
    (hexcess : Tendsto (fun i => ((G i).edgeDifference (p.baselinePattern.graph (ρ i))).edgePolynomial
      (fun _ => (n i : ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ σ : ∀ i, Fin (n i) → Fin p.baselineRoleCount,
      (∀ i a, fiberSize (σ i) a = p.baselineCounts (n i) a) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (p.numberedBaselinePattern.graph (σ i)))
        atTop (𝓝 0) := by
  let x (i : ℕ) (_ : Fin (n i)) : ℝ := (n i : ℝ)⁻¹
  have hx (i : ℕ) : ProbabilityWeights (x i) := by
    have hi : (0 : ℝ) < n i := by exact_mod_cast hn i
    exact ⟨fun _ => inv_nonneg.mpr hi.le,by simp [x,hi.ne']⟩
  have hweights := p.baseline_weights_tendsto_of_excess G ρ x hx hscore hexcess
  have hedit := p.baseline_edit_tendsto_of_excess G ρ x hx hscore hexcess
  let ρn (i : ℕ) := p.baselineNumbering ∘ ρ i
  have hρ (a : Fin p.baselineRoleCount) :
      Tendsto (fun i => (fiberSize (ρn i) a : ℝ) / Fintype.card (Fin (n i))) atTop
        (𝓝 (p.numberedBaselineWeight a)) := by
    have h := (tendsto_pi_nhds.mp hweights) (p.baselineNumbering.symm a)
    simpa only [ρn,FiniteRolePattern.fiberSize_relabel,Fintype.card_fin,x,
      uniform_role_weight,Parameters.numberedBaselineWeight,FiniteRolePattern.pushforward_equiv] using h
  obtain ⟨σ,hσ,_,hmove⟩ := p.numberedBaselinePattern.round_presentations (by decide)
    ρn (by simpa using hn) atTop (by simpa using hsize)
    p.numberedBaselineWeight p.numberedBaselineWeight_probability hρ
  refine ⟨σ,by simpa only [Fintype.card_fin,Parameters.baselineCounts] using hσ,?_⟩
  have hfirst : Tendsto (fun i => (G i).normalizedEditDistance
      (p.numberedBaselinePattern.graph (ρn i))) atTop (𝓝 0) := by
    simpa only [Parameters.numberedBaselinePattern,ρn,FiniteRolePattern.graph_relabel,
      RGraph.normalizedEditDistance_eq_polynomial,Fintype.card_fin,x] using hedit
  apply squeeze_zero (fun i => (G i).normalizedEditDistance_nonneg _) _
    (show Tendsto (fun i => (G i).normalizedEditDistance (p.numberedBaselinePattern.graph (ρn i)) +
      (p.numberedBaselinePattern.graph (ρn i)).normalizedEditDistance (p.numberedBaselinePattern.graph (σ i)))
        atTop (𝓝 0) from by simpa using hfirst.add hmove)
  intro i
  exact (G i).normalizedEditDistance_triangle _ _

end TuranUniversality.StructuralThree.ClockedFixedParameters
