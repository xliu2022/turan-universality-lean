module

public import TuranUniversality.StructuralThree.ClockedIndependentSamples
public import TuranUniversality.StructuralThree.ActualOuterObjective
public import TuranUniversality.StructuralThree.ClassSamplingBounds
public import TuranUniversality.StructuralThree.ActualClusterErrors
public import TuranUniversality.StructuralThree.ClockedCompletionLoss

@[expose] public section

/-! # The actual independent sampler has the original score in expectation

Its loss consists only of original within-class root-shadow mass and the
explicit residual sampling term. The entire original inner coefficient and
inner mass remain fixed throughout the expectation.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingExpectation

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper RootedGraphSplit
  FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ClockedIndependentSamples

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)

local notation "G" => ClockedRawLaw.outerGraph p H
local notation "z" => (fun r => x (Sum.inl r))
local notation "d" => dataWeights p x
local notation "K" => ActualShadowKernel.kernel (G) z
local notation "l" => ActualShadowKernel.linear (G) z
local notation "C" => ActualShadowKernel.constant (G) z
local notation "κ" => ClockedRawLaw.actualCoefficient p H x
local notation "a" => payloadMass p H x

omit [Fintype Data] [DecidableEq Data] in
theorem reassemble : Sum.elim z d = x := by
  funext v
  cases v <;> rfl

theorem outer_isOuter : RootShadow.IsOuter (G) :=
  DecodedPatternOperations.isOuter_normalize _ _ _ (RootedGraphSplit.outer_isOuter H)

theorem outer_objective : (G).edgePolynomial x = QuadraticKernelTwins.objective (C) l K d := by
  rw [← reassemble p x]
  exact ActualOuterObjective.edgePolynomial_eq (G) (outer_isOuter p H) z d

theorem expected_score (hx : ProbabilityWeights x) (hN : 0 < N) (a₀ : Data) :
    (distribution p H x c S N hx a₀).expect (score p H x c S N) =
      (G).edgePolynomial x + κ * a^3 - selectedQuadratic (classMap p H c) K d S -
        (N : ℝ)⁻¹ * QuadraticKernelTwins.bilinear K
          (ClassRepresentativeSampling.residual (classMap p H c) d S)
          (ClassRepresentativeSampling.residual (classMap p H c) d S) := by
  have he := ClassRepresentativeSampling.sampling_expectation (classMap p H c) K
    (fun v => ActualShadowKernel.kernel_diag (G) z v) d (fun v => hx.1 (.inr v)) S N hN a₀ (C) l
  have hpoly (ω : Slot S N → Data) :
      (G).edgePolynomial (weights p H x c S N ω) =
        QuadraticKernelTwins.objective (C) l K (sampledWeights (slotMass (vectors p H x c S N)) ω) :=
    ActualOuterObjective.edgePolynomial_eq (G) (outer_isOuter p H) z _
  unfold score
  rw [FiniteLaw.expect_add, FiniteLaw.expect_const]
  simp_rw [hpoly]
  change (law (slotProbability (vector (classMap p H c) d S N) a₀)
    (slotProbability_probability _ (vector_nonneg _ _ (fun v => hx.1 (.inr v)) S N) a₀)).expect
    (fun ω => QuadraticKernelTwins.objective (C) l K
      (sampledWeights (slotMass (vector (classMap p H c) d S N)) ω)) + κ * a^3 = _
  rw [he, outer_objective p H x]
  ring

theorem expected_score_ge_outer (hx : ProbabilityWeights x) (hN : 0 < N) (a₀ : Data) :
    (G).edgePolynomial x + κ * a^3 - withinQuadratic (classMap p H c) K d - (1 / 2 : ℝ) / N ≤
      (distribution p H x c S N hx a₀).expect (score p H x c S N) := by
  have hprob : ProbabilityWeights (Sum.elim z d) := by rw [reassemble p x]; exact hx
  have hK0 := ActualShadowKernel.kernel_nonneg (G) z (fun r => hx.1 (.inl r))
  have hK1 := ActualClusterErrors.kernel_le_one_probability (G) z d hprob
  have hmass : (∑ v, d v) ≤ 1 := by
    have hs : (∑ r, x (.inl r)) + (∑ v, d v) = 1 := by
      simpa only [Fintype.sum_sum_type, dataWeights] using hx.2
    have hr : 0 ≤ ∑ r, x (.inl r) := Finset.sum_nonneg (fun r _ => hx.1 (.inl r))
    linarith
  have hl := ClassSamplingBounds.sampling_loss_le (classMap p H c) K hK0 hK1 d
    (fun v => hx.1 (.inr v)) hmass S N hN
  rw [loss_sum_eq _ _ _ _ _ hN] at hl
  rw [expected_score p H x c S N hx hN a₀]
  linarith

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

include hH in
theorem normalized_score (hx : ProbabilityWeights x) :
    (ClockedCompletionLoss.normalized p H).edgePolynomial x = (G).edgePolynomial x + κ * a^3 := by
  have hm := ((StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (Effective.decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH).normalize
  exact ProtectedPayloadGraph.actual_score_factorization (G) (inner H)
    ((endpointData H).image Sum.inr) hm.endpoint.atMostOne hm.endpoint.inner_edges x (fun v _ => hx.1 v)

include hH in
theorem expected_score_ge_original (hx : ProbabilityWeights x) (hN : 0 < N) (a₀ : Data) :
    H.edgePolynomial x - withinQuadratic (classMap p H c) K d - (1 / 2 : ℝ) / N ≤
      (distribution p H x c S N hx a₀).expect (score p H x c S N) := by
  have hl := expected_score_ge_outer p H x c S N hx hN a₀
  have hg := H.edgePolynomial_mono (ClockedCompletionLoss.normalized p H)
    (ClockedCompletionLoss.edges_subset_normalized p H) hx.1
  rw [normalized_score p H x β hH hx] at hg
  linarith

end TuranUniversality.StructuralThree.ClockedSamplingExpectation
