module

public import TuranUniversality.StructuralThree.ClockedSamplingTruncation
public import TuranUniversality.StructuralThree.ClockedUnifiedRawMargins

@[expose] public section

/-! # Original mass margins needed by independent sampling

An actual singleton neutral candidate cannot be an inner endpoint.  The
proved original type margins therefore give a uniform positive exterior
mass.  Together with the genuine inner-mass bound, this ensures that a
small-residual truncation leaves positive mass to rescale, with factor at
most two.  The input graph need not be declared or covered.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingMargins

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper RootedGraphSplit
  ClockedIndependentSamples ClockedSamplingTruncation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def exteriorFloor (p : Parameters) : ℝ := 7 / (32 * (Fintype.card p.Roots : ℝ))

theorem exteriorFloor_pos (p : Parameters) : 0 < exteriorFloor p := by
  have hq : (0 : ℝ) < Fintype.card p.Roots := by
    exact_mod_cast p.thresholds.ambiguity.roots_pos
  unfold exteriorFloor
  positivity

def tolerance (p : Parameters) (F : ℝ) : ℝ :=
  min (ClockedUnifiedRawMargins.tolerance p) ((F - p.scalar.macroMaximum) / 2)

theorem tolerance_pos (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < tolerance p F :=
  lt_min (ClockedUnifiedRawMargins.tolerance_pos p) (half_pos (sub_pos.mpr hF))

universe u v
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

local notation "term" => StructuralClockedMachine.terminal p.padding

include hH in
theorem neutral_subset_exterior :
    ActualCandidateMass.dataClass (codePairs p.scalar.codes) H
      (fun C => C = {StructuralPhysicalTypes.neutral term}) ⊆ ActualZeroPooling.exterior H := by
  intro a ha
  have hc : GuardedRootCode.candidates (codePairs p.scalar.codes) H a =
      {StructuralPhysicalTypes.neutral term} := (Finset.mem_filter.mp ha).2
  apply (ActualZeroPooling.mem_exterior H a).mpr
  intro hu
  have hp : StructuralPhysicalTypes.payload term ∈
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer H) a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ClockedActiveRigidity.model p β H hH).endpoint.endpoint_compatible a hu⟩
  rw [RootedDataRestriction.candidates_outer, hc] at hp
  have he := Finset.mem_singleton.mp hp
  norm_num [StructuralPhysicalTypes.payload, StructuralPhysicalTypes.neutral] at he

variable (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
  (F : ℝ) (hF : p.scalar.macroMaximum < F) (hbound : DecoratedUpperBound.{u} p β F)

include hH hx hF hbound in
theorem exterior_mass_lower (hnear : F - tolerance p F ≤ H.edgePolynomial x) :
    exteriorFloor p ≤ exteriorMass p H x := by
  have hm := (ClockedUnifiedRawMargins.margins_of_near p H x β F hF.le hbound hH hx
    (le_trans (sub_le_sub_left (min_le_left _ _) F) hnear)).2
      (StructuralPhysicalTypes.neutral term)
  apply hm.trans
  change (∑ a ∈ ActualCandidateMass.dataClass (codePairs p.scalar.codes) H
    (fun C => C = {StructuralPhysicalTypes.neutral term}), x (.inr a)) ≤ _
  have he : exteriorMass p H x = ∑ a ∈ ActualZeroPooling.exterior H, x (.inr a) := by
    unfold exteriorMass region WeightedRelationSums.mass
    exact Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (neutral_subset_exterior p β H hH)
    (fun a _ _ => hx.1 (.inr a))

include hH hx in
theorem payload_mass_lower (hnear : F - tolerance p F ≤ H.edgePolynomial x) :
    ClockedInnerLimits.massFloor p β F ≤ payloadMass p H x :=
  ClockedInnerRigidity.mass_lower_of_near p β H hH F x hx
    ((sub_le_sub_left (min_le_right _ _) F).trans hnear)

include hH hx hF hbound in
theorem masses_of_near (hnear : F - tolerance p F ≤ H.edgePolynomial x) :
    exteriorFloor p ≤ exteriorMass p H x ∧
      ClockedInnerLimits.massFloor p β F ≤ payloadMass p H x :=
  ⟨exterior_mass_lower p β H hH x hx F hF hbound hnear,
    payload_mass_lower p β H hH x hx F hnear⟩

include hH hx hF hbound in
theorem retained_of_small_residual {Label : Type v} [DecidableEq Label]
    (c : Data → Label) (S : Finset (Option Label)) (hS : none ∈ S)
    (hnear : F - tolerance p F ≤ H.edgePolynomial x)
    (hb : IndependentVectorSampling.mass
      (ClassRepresentativeSampling.residual (classMap p H c) (dataWeights p x) S) ≤ exteriorFloor p / 4) :
    0 < retainedMass p H x c S ∧ discardedMass p H x c S ≤ retainedMass p H x c S := by
  have he := exterior_mass_lower p β H hH x hx F hF hbound hnear
  have hp := exteriorFloor_pos p
  have hs := split_mass p H x c S
  rw [← discarded_eq_residual p H x c S hS] at hb
  constructor <;> linarith

end TuranUniversality.StructuralThree.ClockedSamplingMargins
