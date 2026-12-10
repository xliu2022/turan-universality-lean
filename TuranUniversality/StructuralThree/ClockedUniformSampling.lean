module

public import TuranUniversality.StructuralThree.ClockedSamplingSettings
public import TuranUniversality.StructuralThree.ClockedSamplingEvents
public import TuranUniversality.StructuralThree.ClockedSamplingTruncationBounds

@[expose] public section

/-! # Uniform high-probability actual independent sampling

For a sufficiently near-extremal original legal graph, choose every
original class above a fixed cutoff.  A small residual is redistributed
only inside the exterior; a larger residual is sampled independently.
The resulting genuine product law is supported on the original carrier
and has arbitrarily high probability of producing a covered high-score
actual reduction result.  Roots and the entire inner normalization are
unchanged, and every residual slot lies below the prescribed macroscopic
threshold.  No coverage or type declaration is assumed of the input.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedUniformSampling

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper RootedGraphSplit
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ClockedSamplingTruncation ClockedSamplingSettings

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

universe u
variable (p : Parameters) (β : BinaryWord) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

local notation "c" => ActualExteriorClusters.fullClass H x
local notation "C" => classMap p H c
local notation "F" => ClockedClosedCore.densityScore p β
local notation "K" => ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (Sum.inl r))

omit β in
def selected (τ : ℝ) : Finset (Option Data) :=
  Finset.univ.filter (fun j => τ ≤ mass (cell C (dataWeights p x) j))

omit β in
theorem selected_heavy (τ : ℝ) (j : Option Data) (hj : j ∈ selected p H x τ) :
    τ ≤ mass (cell C (dataWeights p x) j) := (Finset.mem_filter.mp hj).2

omit β in
theorem unselected_light (τ : ℝ) (j : Option Data) (hj : j ∉ selected p H x τ) :
    mass (cell C (dataWeights p x) j) ≤ τ := by
  have hn : ¬ τ ≤ mass (cell C (dataWeights p x) j) :=
    fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  exact (lt_of_not_ge hn).le

/-- A concrete weighting and its genuine independent law on the fixed
original classes.  This certificate is constructed below from actual
legality and the original score alone. -/
structure Sampler (N : ℕ) (τ δ ε η : ℝ) where
  count_pos : 0 < N
  cutoff_pos : 0 < τ
  cutoff_macro : τ ≤ η / 2
  none_selected : none ∈ selected p H x τ
  baseWeights : p.Roots ⊕ Data → ℝ
  probability : ProbabilityWeights baseWeights
  roots_fixed : ∀ r, baseWeights (.inl r) = x (.inl r)
  endpoints_fixed : ∀ a ∈ endpointData H, baseWeights (.inr a) = x (.inr a)
  l1_small : (∑ v, |baseWeights v - x v|) ≤ δ * ε / 32
  source_score : H.edgePolynomial x - δ * ε / 64 ≤ H.edgePolynomial baseWeights
  selected_mass : ∀ j ∈ selected p H x τ,
    τ ≤ mass (cell C (dataWeights p baseWeights) j)
  residual_small : mass (residual C (dataWeights p baseWeights) (selected p H x τ)) / N < η / 2
  good_failure : ∀ a₀ : Data,
    FiniteCoupling.failure
      (distribution p H baseWeights c (selected p H x τ) N probability a₀)
      (ClockedSamplingEvents.Good p β H baseWeights c (selected p H x τ) N a₀ δ) ≤ ε

variable {p β H x} {N : ℕ} {τ δ ε η : ℝ}

theorem Sampler.payload_fixed (Q : Sampler p β H x N τ δ ε η) :
    payloadMass p H Q.baseWeights = payloadMass p H x := by
  rw [payloadMass_eq, payloadMass_eq]
  exact Finset.sum_congr rfl Q.endpoints_fixed

theorem Sampler.innerWeights_fixed (Q : Sampler p β H x N τ δ ε η) :
    innerWeights ((endpointData H).image Sum.inr) Q.baseWeights =
      innerWeights ((endpointData H).image Sum.inr) x := by
  apply innerWeights_congr_on
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  exact Q.endpoints_fixed a ha

theorem Sampler.coefficient_fixed (Q : Sampler p β H x N τ δ ε η) :
    ClockedRawLaw.actualCoefficient p H Q.baseWeights = ClockedRawLaw.actualCoefficient p H x := by
  unfold ClockedRawLaw.actualCoefficient StructuralThree.innerCoefficient
  rw [Q.innerWeights_fixed]

theorem Sampler.good_probability (Q : Sampler p β H x N τ δ ε η) (a₀ : Data) :
    1 - ε ≤ (distribution p H Q.baseWeights c (selected p H x τ) N Q.probability a₀).expect
      (fun ω => if ClockedSamplingEvents.Good p β H Q.baseWeights c (selected p H x τ) N a₀ δ ω then 1 else 0) := by
  rw [ClockedSamplingEvents.good_probability_eq]
  exact sub_le_sub_left (Q.good_failure a₀) 1

variable (p β H x)

theorem of_settings (A : History p β) (δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hη : 0 < η)
    (R : Settings p β F δ ε η)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (hx : ProbabilityWeights x)
    (hnear : F - R.sourceTolerance ≤ H.edgePolynomial x) :
    Nonempty (Sampler p β H x R.count R.cutoff δ ε η) := by
  let S := selected p H x R.cutoff
  have hF := ClockedClosedCore.macro_lt_densityScore p β A
  have hbound : DecoratedUpperBound.{u} p β F := ClockedHaltingLosses.decorated_bound p β A
  have he : F - ClockedSamplingThresholds.tolerance p β F R.classError ≤ H.edgePolynomial x :=
    (sub_le_sub_left R.sourceTolerance_errors F).trans hnear
  have hm : F - ClockedSamplingMargins.tolerance p F ≤ H.edgePolynomial x :=
    (sub_le_sub_left (ClockedSamplingThresholds.tolerance_le_margins p β F R.classError) F).trans he
  have herr := ClockedSamplingThresholds.errors_le p β F hF hbound H hH x hx R.classError R.classError_pos he
  have hdef : F - H.edgePolynomial x ≤ δ * ε / 64 := by
    have ht := R.sourceTolerance_score
    linarith
  have hw : ClockedJoinedClassErrors.withinLoss p H x ≤ δ * ε / 64 :=
    herr.1.trans R.classError_score
  have hp := ClockedSamplingMargins.payload_mass_lower p β H hH x hx F hm
  have ha : 0 < payloadMass p H x := (ClockedInnerLimits.massFloor_pos p β F hF).trans_le hp
  have hS : none ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [cell_mass_payload]
    exact R.cutoff_inner.trans hp
  have hheavy : ∀ j ∈ S, R.cutoff ≤ mass (cell C (dataWeights p x) j) := selected_heavy p H x R.cutoff
  have hlight : ∀ j, j ∉ S → mass (cell C (dataWeights p x) j) ≤ R.cutoff := unselected_light p H x R.cutoff
  let b := ClockedSamplingCoverage.residualMass p H x S
  by_cases hb : b ≤ R.smallResidual
  · have hTr := ClockedSamplingMargins.retained_of_small_residual p β H hH x hx F hF hbound
      c S hS hm (hb.trans R.smallResidual_exterior)
    let y := truncated p H x c S
    have hy : ProbabilityWeights y := ClockedSamplingTruncation.probability p H x c S hx hTr.1
    have hdiscard : discardedMass p H x c S ≤ δ * ε / 64 := by
      rw [discarded_eq_residual p H x c S hS]
      exact hb.trans R.smallResidual_score
    have hbad (a₀ : Data) :
        (distribution p H y c S R.count hy a₀).badMass (score p H y c S R.count) F δ ≤ ε / 4 := by
      have hh := ClockedSamplingTruncationBounds.score_badMass_le p H x c S β hH A hx ha
        hTr.1 hTr.2 hS R.count R.count_pos a₀ δ hδ
      change (distribution p H y c S R.count hy a₀).badMass (score p H y c S R.count) F δ ≤
        (F - H.edgePolynomial x + discardedMass p H x c S +
          4 * ClockedJoinedClassErrors.withinLoss p H x + (1 / 2 : ℝ) / R.count) / δ at hh
      apply hh.trans
      apply (div_le_iff₀ hδ).mpr
      have hr := R.residual_score
      nlinarith
    have hcov (a₀ : Data) :
        (distribution p H y c S R.count hy a₀).expect
          (IndependentSampleCoverage.failure (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
            (slotMass (vectors p H y c S R.count))) ≤ ε / 4 := by
      have hh := ClockedSamplingTruncationBounds.expected_failure_le p H x c S hx hTr.1 hTr.2
        hS R.count R.count_pos a₀ R.cutoff R.cutoff_pos hheavy
      rw [ClockedSamplingCoverage.crossMass_eq p H x] at hh
      exact hh.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left herr.2 (by norm_num : (0 : ℝ) ≤ 4))
        (sq_nonneg R.cutoff)).trans R.coverage_small)
    refine ⟨{
      count_pos := R.count_pos
      cutoff_pos := R.cutoff_pos
      cutoff_macro := R.cutoff_macro
      none_selected := hS
      baseWeights := y
      probability := hy
      roots_fixed := root_unchanged p H x c S
      endpoints_fixed := endpoint_unchanged p H x c S
      l1_small := ?_
      source_score := ?_
      selected_mass := fun j hj => (hheavy j hj).trans (selected_class_ge p H x c S hx hTr.1 j hj)
      residual_small := ?_
      good_failure := ?_
    }⟩
    · rw [ClockedSamplingTruncation.l1_eq p H x c S hx hTr.1]
      linarith
    · have hs := (abs_le.mp (ClockedSamplingTruncation.score_change p H x c S hx hTr.1)).2
      linarith
    · rw [residual_mass_zero p H x c S hS, zero_div]
      exact half_pos hη
    · intro a₀
      have hg := ClockedSamplingEvents.failure_le p β H y c S R.count hy a₀ δ
      have hc := hcov a₀
      have hs := hbad a₀
      linarith
  · have hbpos : 0 < b := R.smallResidual_pos.trans (lt_of_not_ge hb)
    have hbad (a₀ : Data) :
        (distribution p H x c S R.count hx a₀).badMass (score p H x c S R.count) F δ ≤ ε / 4 := by
      have hu := (all_supported p H x c S R.count hx a₀).imp (fun ω hω =>
        score_le_density p H x c S R.count β hH A hx ha R.count_pos hS a₀ ω hω)
      have hl := ClockedSamplingExpectation.expected_score_ge_original p H x c S R.count β hH hx R.count_pos a₀
      change H.edgePolynomial x - ClockedJoinedClassErrors.withinLoss p H x - (1 / 2 : ℝ) / R.count ≤ _ at hl
      have hh := FiniteLaw.badMass_le_deficit (distribution p H x c S R.count hx a₀)
        (score p H x c S R.count)
        (H.edgePolynomial x - ClockedJoinedClassErrors.withinLoss p H x - (1 / 2 : ℝ) / R.count)
        F F δ hδ le_rfl hu hl
      apply hh.trans
      apply (div_le_iff₀ hδ).mpr
      have hr := R.residual_score
      nlinarith
    have hcov (a₀ : Data) :
        (distribution p H x c S R.count hx a₀).expect (ClockedSamplingCoverage.failure p H x S R.count) ≤ ε / 4 := by
      have hh := ClockedSamplingCoverage.expected_failure_le p H x S R.count hx R.count_pos a₀
        R.cutoff R.cutoff_pos hheavy hlight hbpos
      have hl := large_residual_bound R.count R.cutoff R.smallResidual b
        (ClockedJoinedClassErrors.crossLoss p H x) R.cutoff_pos R.smallResidual_pos (le_of_not_ge hb)
        (ClockedJoinedClassErrors.crossLoss_nonneg p H x hx)
      apply hh.trans (hl.trans _)
      have hq : 0 ≤ coefficient R.count R.cutoff R.smallResidual :=
        (coefficient_pos _ _ _ R.cutoff_pos R.smallResidual_pos).le
      have hprod := mul_le_mul_of_nonneg_left herr.2 hq
      have hlarge := R.coverage_large
      linarith
    refine ⟨{
      count_pos := R.count_pos
      cutoff_pos := R.cutoff_pos
      cutoff_macro := R.cutoff_macro
      none_selected := hS
      baseWeights := x
      probability := hx
      roots_fixed := fun _ => rfl
      endpoints_fixed := fun _ _ => rfl
      l1_small := ?_
      source_score := ?_
      selected_mass := hheavy
      residual_small := ?_
      good_failure := ?_
    }⟩
    · simp only [sub_self, abs_zero, Finset.sum_const_zero]
      positivity
    · have hh : 0 ≤ δ * ε / 64 := by positivity
      linarith
    · exact (div_le_div_of_nonneg_right
        (ClockedSamplingEvents.residual_mass_le_one p H x c S hx)
        (Nat.cast_nonneg R.count)).trans_lt R.residual_macro
    · intro a₀
      have hg := ClockedSamplingEvents.failure_le p β H x c S R.count hx a₀ δ
      have hc := hcov a₀
      change (distribution p H x c S R.count hx a₀).expect
        (IndependentSampleCoverage.failure (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
          (slotMass (vectors p H x c S R.count))) ≤ ε / 4 at hc
      have hs := hbad a₀
      linarith

theorem exists_uniform (A : History p β) (δ ε η : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ R : Settings p β F δ ε η,
      ∀ (Data : Type u) [Fintype Data] [DecidableEq Data]
        (H : RGraph (p.Roots ⊕ Data) 3) (_hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
        (x : p.Roots ⊕ Data → ℝ) (_hx : ProbabilityWeights x),
        F - R.sourceTolerance ≤ H.edgePolynomial x →
          Nonempty (Sampler p β H x R.count R.cutoff δ ε η) := by
  obtain ⟨R⟩ := exists_settings p β F δ ε η (ClockedClosedCore.macro_lt_densityScore p β A) hδ hε hη
  exact ⟨R, fun _ _ _ H hH x hx hs => of_settings p β H x A δ ε η hδ hε hη R hH hx hs⟩

end TuranUniversality.StructuralThree.ClockedUniformSampling
