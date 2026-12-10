module

public import TuranUniversality.StructuralThree.ClockedBaselineProfile
public import Mathlib.Topology.Bases

@[expose] public section

/-! # Convergence to the actual fixed macro proportions

Uniqueness on the full simplex, without a block-constant input, forces
all original root and aggregate type coordinates to converge whenever
their macro scores converge. The second result supplies that score
convergence from an actual saturated graph and vanishing inner weight.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

theorem Parameters.macro_maximizer_eq (p : Parameters)
    (w : p.Roots ⊕ p.PhysicalKinds → ℝ) (hw : ProbabilityWeights w)
    (hmax : p.scalar.jointPhi w = p.scalar.macroMaximum) : w = p.baselineWeight := by
  have h := p.admissible
  exact p.scalar.maximizers_eq w p.scalar.maximumWeights
    OrdinaryConcreteDeclaredReduction.epsilon (2*p.moduleHalf)
    hw p.scalar.maximumWeights_probability hmax rfl
    h.score.ambiguity.kinds_pos h.score.ambiguity.epsilon_pos
    h.score.ambiguity.epsilon_le h.score.ambiguity.epsilon_mass
    h.score.ambiguity.module_bound h.score.ambiguity.reference_size
    h.score.ambiguity.localization_size h.score.ambiguity.quartic_size
    h.score.root_size h.score.type_size h.blocks h.curvature_base h.curvature_modules

theorem Parameters.macro_weights_tendsto (p : Parameters)
    (w : ℕ → p.Roots ⊕ p.PhysicalKinds → ℝ)
    (hw : ∀ n, ProbabilityWeights (w n))
    (hs : Tendsto (fun n => p.scalar.jointPhi (w n)) atTop (𝓝 p.scalar.macroMaximum)) :
    Tendsto w atTop (𝓝 p.baselineWeight) := by
  apply probabilityWeights_isCompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hw)
  intro y hy hcluster
  obtain ⟨f,hf,hft⟩ := hcluster.tendsto_subseq
  have hcont := p.scalar.continuous_jointPhi.continuousAt.tendsto.comp hft
  have hlim := hs.comp hf.tendsto_atTop
  exact p.macro_maximizer_eq y hy (tendsto_nhds_unique hcont hlim)

universe u c
variable (p : Parameters)
  {Data : ℕ → Type u} [∀ n, Fintype (Data n)] [∀ n, DecidableEq (Data n)]
  {Components : ℕ → Type c} [∀ n, Fintype (Components n)]

theorem Parameters.saturated_macro_weights_tendsto
    (P : ∀ n, SaturatedPresentation p.scalar (Data n) (Components n))
    (z : ℕ → p.Roots → ℝ) (x : ∀ n, Data n → ℝ)
    (hx : ∀ n, ProbabilityWeights (Sum.elim (z n) (x n)))
    (hs : Tendsto (fun n => (P n).graph.edgePolynomial (Sum.elim (z n) (x n)))
      atTop (𝓝 p.scalar.macroMaximum))
    (hi : Tendsto (fun n => (P n).inner.edgePolynomial (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => Sum.elim (z n) ((typePartition (P n).kind).mass (x n)))
      atTop (𝓝 p.baselineWeight) := by
  have hp (n : ℕ) :
      ProbabilityWeights (Sum.elim (z n) ((typePartition (P n).kind).mass (x n))) := by
    constructor
    · intro a
      cases a with
      | inl r => exact (hx n).1 (Sum.inl r)
      | inr A => exact mass_nonneg _ _ (fun a => (hx n).1 (Sum.inr a)) A
    · rw [Fintype.sum_sum_type]
      change (∑ r, z n r) + typeMass ((typePartition (P n).kind).mass (x n)) = 1
      rw [typeMass_mass]
      simpa only [typeMass,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using (hx n).2
  apply p.macro_weights_tendsto _ hp
  have hlo (n : ℕ) :
      (P n).graph.edgePolynomial (Sum.elim (z n) (x n)) - (P n).inner.edgePolynomial (x n)
        ≤ p.scalar.jointPhi (Sum.elim (z n) ((typePartition (P n).kind).mass (x n))) := by
    have h := (P n).edgePolynomial_le_phi_add_inner (z n) (x n)
      (fun r => (hx n).1 (Sum.inl r))
    change _ ≤ p.scalar.phi (z n) ((typePartition (P n).kind).mass (x n))
    change (P n).graph.edgePolynomial (Sum.elim (z n) (x n)) ≤ _ at h
    linarith
  have hhi (n : ℕ) := p.scalar.jointPhi_le_macroMaximum _ (hp n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hs.sub hi) tendsto_const_nhds hlo hhi

end TuranUniversality.StructuralThree.ClockedFixedParameters
