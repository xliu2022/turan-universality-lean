module

public import TuranUniversality.StructuralThree.ClockedSampledResult
public import TuranUniversality.StructuralThree.ClockedSampledScore
public import TuranUniversality.StructuralThree.ClassSamplingSupport
public import TuranUniversality.StructuralThree.JoinedClassPartition
public import TuranUniversality.StructuralThree.IndependentSampleCoverage

@[expose] public section

/-! # Genuine independent samples of the actual compiled outer graph

The original inner graph and its normalized coefficient are retained. The
endpoint class contributes one independent representative carrying exactly
its original total mass. Every covered sample is an actual `ReductionResult`,
and every supported sample obeys the already proved actual density bound.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedIndependentSamples

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper RootedGraphSplit
  FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ProtectedReducedBridge

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)

def dataWeights (a : Data) : ℝ := x (.inr a)

def classMap : Data → Option Label := JoinedClassPartition.join (endpointData H) c

def vectors : Slot S N → Data → ℝ := vector (classMap p H c) (dataWeights p x) S N

def weights (ω : Slot S N → Data) : p.Roots ⊕ Data → ℝ :=
  Sum.elim (fun r => x (.inl r)) (sampledWeights (slotMass (vectors p H x c S N)) ω)

def payloadMass : ℝ := innerMass ((endpointData H).image Sum.inr) x

omit [Fintype Data] in
theorem payloadMass_eq : payloadMass p H x = ∑ a ∈ endpointData H, x (.inr a) := by
  unfold payloadMass innerMass
  rw [Finset.sum_image]
  intro a _ b _ h
  exact Sum.inr.inj h

theorem cell_mass_payload : mass (cell (classMap p H c) (dataWeights p x) none) = payloadMass p H x := by
  unfold classMap
  rw [JoinedClassPartition.payload_mass]
  exact (payloadMass_eq p H x).symm

theorem vectors_nonneg (hx : ProbabilityWeights x) (i : Slot S N) (a : Data) :
    0 ≤ vectors p H x c S N i a :=
  vector_nonneg _ _ (fun a => hx.1 (.inr a)) S N i a

theorem probability (hx : ProbabilityWeights x) (hN : 0 < N) (ω : Slot S N → Data) :
    ProbabilityWeights (weights p H x c S N ω) := by
  constructor
  · intro a
    cases a with
    | inl r => exact hx.1 (.inl r)
    | inr a =>
        exact sampledWeights_nonneg (slotMass (vectors p H x c S N))
          (fun i => IndependentVectorSampling.mass_nonneg _ (vectors_nonneg p H x c S N hx i)) ω a
  · change (∑ a, weights p H x c S N ω a) = 1
    rw [Fintype.sum_sum_type]
    change (∑ r, x (.inl r)) +
      (∑ a, sampledWeights (slotMass (vectors p H x c S N)) ω a) = 1
    change (∑ r, x (.inl r)) +
      (∑ a, sampledWeights (slotMass (vector (classMap p H c) (dataWeights p x) S N)) ω a) = 1
    rw [ClassSamplingSupport.sampled_mass (classMap p H c) (dataWeights p x) S N hN]
    simpa only [Fintype.sum_sum_type, dataWeights] using hx.2

def distribution (hx : ProbabilityWeights x) (a₀ : Data) : FiniteLaw (Slot S N → Data) :=
  law (slotProbability (vectors p H x c S N) a₀)
    (slotProbability_probability _ (vectors_nonneg p H x c S N hx) a₀)

abbrev Supported (a₀ : Data) (ω : Slot S N → Data) : Prop :=
  ClassSamplingSupport.Supported (classMap p H c) (dataWeights p x) S N a₀ ω

theorem all_supported (hx : ProbabilityWeights x) (a₀ : Data) :
    (distribution p H x c S N hx a₀).All (Supported p H x c S N a₀) :=
  ClassSamplingSupport.all_supported _ _ (fun a => hx.1 (.inr a)) S N a₀

def picked (hS : none ∈ S) (ω : Slot S N → Data) : Data := ω (.inl ⟨none, hS⟩)

theorem picked_mem (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x)
    (hS : none ∈ S) (a₀ : Data) (ω : Slot S N → Data)
    (hω : Supported p H x c S N a₀ ω) : picked S N hS ω ∈ endpointData H := by
  have hm : 0 < mass (cell (classMap p H c) (dataWeights p x) none) := by
    rw [cell_mass_payload]
    exact ha
  have he := ClassSamplingSupport.selected_point_mem (classMap p H c) (dataWeights p x)
    (fun a => hx.1 (.inr a)) S N a₀ ω hω ⟨none,hS⟩ hm
  exact (JoinedClassPartition.join_eq_none _ _ _).mp he

theorem picked_weight (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x)
    (hS : none ∈ S) (a₀ : Data) (ω : Slot S N → Data)
    (hω : Supported p H x c S N a₀ ω) :
    weights p H x c S N ω (.inr (picked S N hS ω)) = payloadMass p H x := by
  have hm : 0 < mass (cell (classMap p H c) (dataWeights p x) none) := by
    rw [cell_mass_payload]
    exact ha
  have he := ClassSamplingSupport.selected_point_mass (classMap p H c) (dataWeights p x)
    (fun a => hx.1 (.inr a)) S N a₀ ω hω ⟨none,hS⟩ hm
  exact he.trans (cell_mass_payload p H x c)

theorem single_endpoint (hx : ProbabilityWeights x) (hS : none ∈ S) (a₀ : Data)
    (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω)
    (b : Data) (hb : b ∈ endpointData H) (hne : b ≠ picked S N hS ω) :
    weights p H x c S N ω (.inr b) = 0 := by
  have he := ClassSamplingSupport.sampled_on_selected_cell (classMap p H c) (dataWeights p x)
    (fun a => hx.1 (.inr a)) S N a₀ ω hω ⟨none,hS⟩ b
    ((JoinedClassPartition.join_eq_none _ _ _).mpr hb)
  exact he.trans (ite_eq_right (Ne.symm hne))

def Covered (ω : Slot S N → Data) : Prop :=
  IndependentSampleCoverage.Covered (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
    (slotMass (vectors p H x c S N)) ω

theorem covered_support (hx : ProbabilityWeights x) (ω : Slot S N → Data)
    (hω : Covered p H x c S N ω) :
    DecodedMatchingExtraction.Covered (ClockedRawLaw.outerGraph p H)
      (dataSupport (weights p H x c S N ω)) := by
  intro a ha b hb hab
  exact IndependentSampleCoverage.original_support_covered _ _
    (fun i => IndependentVectorSampling.mass_nonneg _ (vectors_nonneg p H x c S N hx i)) ω hω a b
    ((mem_dataSupport _ a).mp ha) ((mem_dataSupport _ b).mp hb) hab

def score (ω : Slot S N → Data) : ℝ :=
  (ClockedRawLaw.outerGraph p H).edgePolynomial (weights p H x c S N ω) +
    ClockedRawLaw.actualCoefficient p H x * (payloadMass p H x)^3

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

include hH in
theorem score_le_density (A : History p β) (hx : ProbabilityWeights x)
    (ha : 0 < payloadMass p H x) (hN : 0 < N) (hS : none ∈ S) (a₀ : Data)
    (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω) :
    score p H x c S N ω ≤ ClockedClosedCore.densityScore p β := by
  have hm := ((StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (Effective.decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
    p.scalar.rootBlock (StructuralClockedMachine.rules p.padding β) H).mp hH).normalize
  have hs := ClockedSampledScore.score_le_density p β A _ (inner H) (endpointData H) hm x
    (weights p H x c S N ω) hx (probability p H x c S N hx hN ω) (ne_of_gt ha)
    (picked S N hS ω) (picked_mem p H x c S N hx ha hS a₀ ω hω)
    (single_endpoint p H x c S N hx hS a₀ ω hω)
  rw [picked_weight p H x c S N hx ha hS a₀ ω hω] at hs
  exact hs

def result (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x)
    (hN : 0 < N) (hS : none ∈ S) (a₀ : Data) (ω : Slot S N → Data)
    (hω : Supported p H x c S N a₀ ω) (hcover : Covered p H x c S N ω) :=
  ClockedSampledResult.resultOfSample p β H hH x (weights p H x c S N ω) hx
    (probability p H x c S N hx hN ω) (fun _ => rfl) (picked S N hS ω)
    (picked_mem p H x c S N hx ha hS a₀ ω hω)
    (single_endpoint p H x c S N hx hS a₀ ω hω)
    (covered_support p H x c S N hx ω hcover)

theorem result_score (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x)
    (hN : 0 < N) (hS : none ∈ S) (a₀ : Data) (ω : Slot S N → Data)
    (hω : Supported p H x c S N a₀ ω) (hcover : Covered p H x c S N ω) :
    (result p H x c S N β hH hx ha hN hS a₀ ω hω hcover).score = score p H x c S N ω := by
  change (ClockedRawLaw.outerGraph p H).edgePolynomial (weights p H x c S N ω) +
    ClockedRawLaw.actualCoefficient p H x * (weights p H x c S N ω (.inr (picked S N hS ω)))^3 = _
  rw [picked_weight p H x c S N hx ha hS a₀ ω hω]
  rfl

end TuranUniversality.StructuralThree.ClockedIndependentSamples
