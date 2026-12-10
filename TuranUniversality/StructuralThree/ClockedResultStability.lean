module

public import TuranUniversality.StructuralThree.ClockedResultSelection
public import TuranUniversality.StructuralThree.ClockedOptimizerConvergence

/-!
# Uniform stability on actual terminal leaves, in their original weights

Near the actual ordinary optimum, the proved canonical comparison is
close to its unique phase optimizer.  Every original root and named core
coordinate, and the original neutral candidate class, has a fixed positive
margin.  Ambiguity, the coefficient gap, and the entire indexed exterior
square mass are simultaneously small.  The thresholds are independent
of the original carrier size.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultStability

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ClockedResultAmbiguity ClockedResultClosedCore ClockedOptimizers ClockedOptimizerConvergence

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 800000

universe u
variable (p : Parameters) (β : BinaryWord) (A : History p β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data)) (C : Selection p β R A) (hC : C.HasBounds)

include hC in
theorem exterior_indexed_lt_of_deficit (ε : ℝ) (hε : 0 < ε)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ε)
    (d : Carrier p β R) (k : p.PhysicalKinds)
    (hd : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer (graph p β R)) d = {k})
    (hk : k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    C.comparison.exteriorWeights d < ε := by
  have hx := C.comparison.exteriorWeights_nonneg (fun d => (C.normalized_probability hC).1 (.inr d))
  have hm := ClockedClosedCoreAtoms.exterior_mass_le_one p β (graph p β R)
    (graph_free p β R) (graph_covered p β R) (declaredKind p β R) A
    (rootWeight p β R) (dataWeight p β R) C.active R.coefficient
    (C.normalized_probability hC) C.phase C.comparison
  have hD := (mul_lt_mul_iff_right₀ (ClockedDeclaredMargins.gamma_pos p)).mp
    ((C.exterior_budget hC).trans_lt hsmall)
  exact ClockedExteriorAtoms.indexed_lt p β (graph p β R) (graph_free p β R) (graph_covered p β R)
    C.comparison.exteriorWeights hx hm (C.anchor_zero hC) ε hε hD d k hd hk

include hC in
theorem original_exterior_square_le_of_deficit (ε : ℝ) (hε : 0 < ε)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ε)
    (I : Finset Data) (hI : ∀ b ∈ I, ∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k} ∧
        k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    ∑ b ∈ I, (C.originalExteriorWeight b)^2 ≤ ε :=
  original_indexed_square_le p β R A C.phase C.active C.comparison (C.retained hC) ε hε
    (exterior_indexed_lt_of_deficit p β A R C hC ε hε hsmall) I hI

/-- This single statement supplies actual original vertices and all
normalization, geometry, optimizer, and small-exterior conclusions. -/
theorem exists_uniform_original_stability : ∃ η : ℝ, 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (Data : Type u) [Fintype Data] [DecidableEq Data],
      ∀ R : ReductionResult p β (Data := Data), densityScore p β - δ ≤ R.score →
      ∃ C : Selection p β R A, C.HasBounds ∧
        dist C.weights (optimizer p β A C.phase) < ε ∧
        ambiguity p β R < ε ∧
        |R.coefficient - ClockedCompletedUpper.innerCoefficient β| < ε ∧
        (∀ r, η < R.terminal.weights (.inl r)) ∧
        (∀ i, η < R.terminal.weights (.inr (C.originalEmbedding i))) ∧
        η < ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph
          (fun c => c = {neutral (StructuralClockedMachine.terminal p.padding)})
          (fun b => R.terminal.weights (.inr b)) ∧
        (∀ I : Finset Data,
          (∀ b ∈ I, ∃ k : p.PhysicalKinds,
            GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k} ∧
              k ≠ neutral (StructuralClockedMachine.terminal p.padding)) →
          ∑ b ∈ I, (C.originalExteriorWeight b)^2 ≤ ε) := by
  obtain ⟨η, δm, hη, hδm, hmarg⟩ := exists_positive_margins p β A
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro ε hε
  obtain ⟨δd, hδd, hdist⟩ := exists_uniform_gap p β A ε hε
  have hg := p.scalar.ambiguityGap_pos OrdinaryConcreteDeclaredReduction.epsilon
    (2 * p.moduleHalf) p.thresholds.ambiguity
  let bounds : Fin 7 → ℝ := ![(densityScore p β - p.scalar.macroMaximum) / 2,
    δm, δd, p.scalar.ambiguityGap / 2,
    ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ε / 2,
    p.scalar.ambiguityGap * ε / 2, ε * η^3 / 2]
  have hpos : ∀ i, 0 < bounds i := by
    intro i
    fin_cases i
    · exact half_pos (sub_pos.mpr (macro_lt_densityScore p β A))
    · exact hδm
    · exact hδd
    · exact half_pos hg
    · exact half_pos (mul_pos (ClockedDeclaredMargins.gamma_pos p) (ClockedExteriorAtoms.threshold_pos p ε hε))
    · exact half_pos (mul_pos hg hε)
    · exact half_pos (mul_pos hε (pow_pos hη 3))
  obtain ⟨δ, hδ, hb⟩ := exists_positive_lower bounds hpos
  refine ⟨δ, hδ, ?_⟩
  intro Data _ _ R hnear
  have h0 : δ ≤ (densityScore p β - p.scalar.macroMaximum) / 2 := hb 0
  have h1 : δ ≤ δm := hb 1
  have h2 : δ ≤ δd := hb 2
  have h3 : δ ≤ p.scalar.ambiguityGap / 2 := hb 3
  have h4 : δ ≤ ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ε / 2 := hb 4
  have h5 : δ ≤ p.scalar.ambiguityGap * ε / 2 := hb 5
  have h6 : δ ≤ ε * η^3 / 2 := hb 6
  have hgain : p.scalar.macroMaximum < R.score := by linarith [macro_lt_densityScore p β A]
  obtain ⟨C, hC⟩ := exists_selection p β R A hgain
  have hscore := C.score_lower hC
  have hmargin := hmarg C.phase C.weights (C.probability hC) (by linarith)
  have hamb := C.ambiguity_budget hC
  have hw : ambiguity p β R ≤ 1 / 2 := by nlinarith
  have hret : 1 / 2 ≤ 1 - ambiguity p β R := by linarith
  have hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ε := by
    have hh := mul_pos (ClockedDeclaredMargins.gamma_pos p) (ClockedExteriorAtoms.threshold_pos p ε hε)
    linarith
  have hambsmall : ambiguity p β R < ε := by nlinarith
  have hcoeffsmall : |R.coefficient - ClockedCompletedUpper.innerCoefficient β| < ε := by
    have hk : R.coefficient ≤ ClockedCompletedUpper.innerCoefficient β := R.coefficient_le_density
    have hpay := hmargin.2.1 CylinderPhysicalModel.payload
    change η < core C.comparison.weights CylinderPhysicalModel.payload at hpay
    rw [C.comparison.payload_weight] at hpay
    have hc := C.coefficient_budget hC
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hpay.le 3)
      (sub_nonneg.mpr hk)
    have hlt : (ClockedCompletedUpper.innerCoefficient β - R.coefficient) * η^3 < ε * η^3 := by
      have hh := mul_pos hε (pow_pos hη 3)
      nlinarith
    have hh := (mul_lt_mul_iff_left₀ (pow_pos hη 3)).mp hlt
    rw [abs_of_nonpos (sub_nonpos.mpr hk)]
    linarith
  refine ⟨C, hC, hdist C.phase C.weights (C.probability hC) (by linarith), hambsmall, hcoeffsmall, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [C.root_original_eq hC]
    have hmul := mul_le_mul_of_nonneg_right hret (hη.trans (hmargin.1 r)).le
    linarith [hmargin.1 r]
  · intro i
    rw [C.core_original_eq hC]
    have hmul := mul_le_mul_of_nonneg_right hret (hη.trans (hmargin.2.1 i)).le
    linarith [hmargin.2.1 i]
  · rw [C.neutral_original_eq hC]
    have hmul := mul_le_mul_of_nonneg_right hret (hη.trans hmargin.2.2).le
    linarith [hmargin.2.2]
  · intro I hI
    exact original_exterior_square_le_of_deficit p β A R C hC ε hε hsmall I hI

end TuranUniversality.StructuralThree.ClockedResultStability
