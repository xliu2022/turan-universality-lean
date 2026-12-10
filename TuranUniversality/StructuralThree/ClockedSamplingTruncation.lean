module

public import TuranUniversality.StructuralThree.ClockedSamplingCoverage
public import TuranUniversality.StructuralThree.FiniteSubsetTruncation

@[expose] public section

/-! # Removing a small residual before actual independent sampling

Only exterior weights are redistributed.  The class map, graph, roots,
entire inner graph and its normalized weights remain fixed.  Every
selected class survives, the residual becomes zero, and the original
within-class and cross-class errors increase by at most the square of
the explicit exterior rescaling factor.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingTruncation

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper RootedGraphSplit
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label))

def region : Finset (p.Roots ⊕ Data) := (ActualZeroPooling.exterior H).image Sum.inr

def retainedData : Finset Data :=
  (ActualZeroPooling.exterior H).filter (fun a => classMap p H c a ∈ S)

def retained : Finset (p.Roots ⊕ Data) := (retainedData p H c S).image Sum.inr

def discardedMass : ℝ := WeightedRelationSums.mass (region p H \ retained p H c S) x

def retainedMass : ℝ := WeightedRelationSums.mass (retained p H c S) x

def exteriorMass : ℝ := WeightedRelationSums.mass (region p H) x

def scale : ℝ := exteriorMass p H x / retainedMass p H x c S

def truncated : p.Roots ⊕ Data → ℝ :=
  FiniteSubsetTruncation.weights (region p H) (retained p H c S) x

theorem mem_region_data (a : Data) :
    (.inr a : p.Roots ⊕ Data) ∈ region p H ↔ a ∈ ActualZeroPooling.exterior H := by
  simp only [region, Finset.mem_image, Sum.inr.injEq, exists_eq_right]

theorem mem_retained_data (a : Data) :
    (.inr a : p.Roots ⊕ Data) ∈ retained p H c S ↔
      a ∈ ActualZeroPooling.exterior H ∧ classMap p H c a ∈ S := by
  simp only [retained, retainedData, Finset.mem_image, Sum.inr.injEq, exists_eq_right,
    Finset.mem_filter]

theorem retained_subset : retained p H c S ⊆ region p H :=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem split_mass : discardedMass p H x c S + retainedMass p H x c S = exteriorMass p H x :=
  FiniteSubsetTruncation.split_mass (retained_subset p H c S) x

theorem root_unchanged (r : p.Roots) : truncated p H x c S (.inl r) = x (.inl r) := by
  apply FiniteSubsetTruncation.outside _ _ (retained_subset p H c S)
  simp [region]

theorem endpoint_unchanged (a : Data) (ha : a ∈ endpointData H) :
    truncated p H x c S (.inr a) = x (.inr a) := by
  apply FiniteSubsetTruncation.outside _ _ (retained_subset p H c S)
  simpa only [region, Finset.mem_image, Sum.inr.injEq, exists_eq_right,
    ActualZeroPooling.mem_exterior, not_not] using ha

theorem payloadMass_unchanged : payloadMass p H (truncated p H x c S) = payloadMass p H x := by
  rw [payloadMass_eq, payloadMass_eq]
  exact Finset.sum_congr rfl (fun a ha => endpoint_unchanged p H x c S a ha)

theorem innerWeights_unchanged :
    innerWeights ((endpointData H).image Sum.inr) (truncated p H x c S) =
      innerWeights ((endpointData H).image Sum.inr) x := by
  apply innerWeights_congr_on
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  exact endpoint_unchanged p H x c S a ha

theorem coefficient_unchanged :
    ClockedRawLaw.actualCoefficient p H (truncated p H x c S) =
      ClockedRawLaw.actualCoefficient p H x := by
  unfold ClockedRawLaw.actualCoefficient StructuralThree.innerCoefficient
  rw [innerWeights_unchanged]

theorem inner_polynomial_unchanged :
    (inner H).edgePolynomial (truncated p H x c S) = (inner H).edgePolynomial x := by
  apply FiniteSubsetTruncation.unchanged_polynomial _ _ _ (retained_subset p H c S)
  intro e he v hv
  cases v with
  | inl r => simp [region]
  | inr a =>
    have ha : a ∈ endpointData H := (mem_endpointData H a).mpr ⟨e, he, hv⟩
    simpa only [region, Finset.mem_image, Sum.inr.injEq, exists_eq_right,
      ActualZeroPooling.mem_exterior, not_not] using ha

theorem probability (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    ProbabilityWeights (truncated p H x c S) :=
  FiniteSubsetTruncation.probabilityWeights _ _ (retained_subset p H c S) x hx hT

theorem l1_eq (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    (∑ v, |truncated p H x c S v - x v|) = 2 * discardedMass p H x c S :=
  FiniteSubsetTruncation.l1_eq _ _ (retained_subset p H c S) x hx.1 hT

theorem score_change (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    |H.edgePolynomial x - H.edgePolynomial (truncated p H x c S)| ≤ discardedMass p H x c S :=
  FiniteSubsetTruncation.score_change H _ _ (retained_subset p H c S) x hx hT

theorem discarded_eq_residual (hS : none ∈ S) :
    discardedMass p H x c S = mass (residual (classMap p H c) (dataWeights p x) S) := by
  have hs : region p H \ retained p H c S =
      (Finset.univ.filter (fun a => classMap p H c a ∉ S)).image Sum.inr := by
    ext v
    cases v with
    | inl r => simp [region, retained]
    | inr a =>
      simp only [Finset.mem_sdiff, mem_region_data, mem_retained_data,
        Finset.mem_image, Sum.inr.injEq, exists_eq_right, Finset.mem_filter,
        Finset.mem_univ, true_and, ActualZeroPooling.mem_exterior]
      by_cases ha : a ∈ endpointData H
      · simp only [ha, not_true_eq_false, false_and, classMap,
          JoinedClassPartition.join, ite_true, hS]
      · simp only [ha, not_false_eq_true, true_and]
  unfold discardedMass WeightedRelationSums.mass
  rw [hs, Finset.sum_image]
  · simp only [Finset.sum_filter, mass, ClassRepresentativeSampling.residual, dataWeights, ite_not]
  · intro a _ b _ h
    exact Sum.inr.inj h

theorem residual_zero (hS : none ∈ S) (a : Data) :
    residual (classMap p H c) (dataWeights p (truncated p H x c S)) S a = 0 := by
  by_cases hs : classMap p H c a ∈ S
  · exact ite_eq_left hs
  · have he : a ∈ ActualZeroPooling.exterior H := by
      apply (ActualZeroPooling.mem_exterior H a).mpr
      intro ha
      apply hs
      simpa only [classMap, JoinedClassPartition.join, ite_eq_left ha] using hS
    have hr : (.inr a : p.Roots ⊕ Data) ∈ region p H \ retained p H c S := by
      simp only [Finset.mem_sdiff, mem_region_data, mem_retained_data, he, hs,
        and_false, not_false_eq_true, and_self]
    change (if classMap p H c a ∈ S then 0 else truncated p H x c S (.inr a)) = 0
    rw [ite_eq_right hs]
    exact FiniteSubsetTruncation.removed _ _ x _ hr

theorem residual_mass_zero (hS : none ∈ S) :
    mass (residual (classMap p H c) (dataWeights p (truncated p H x c S)) S) = 0 := by
  unfold mass
  simp only [residual_zero p H x c S hS, Finset.sum_const_zero]

theorem scale_ge_one (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    1 ≤ scale p H x c S := by
  apply (le_div_iff₀ hT).mpr
  simpa only [one_mul, retainedMass, exteriorMass] using
    WeightedRelationSums.mass_mono (retained_subset p H c S) x hx.1

theorem scale_le_two (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S) : scale p H x c S ≤ 2 := by
  have hs := split_mass p H x c S
  apply (div_le_iff₀ hT).mpr
  linarith

theorem coordinate_le_scale (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (v : p.Roots ⊕ Data) : truncated p H x c S v ≤ scale p H x c S * x v := by
  have hscale := scale_ge_one p H x c S hx hT
  change (if v ∈ retained p H c S then scale p H x c S * x v
    else if v ∈ region p H then 0 else x v) ≤ _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (le_trans (by norm_num) hscale) (hx.1 v)
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (hx.1 v)

theorem selected_class_ge (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (j : Option Label) (hj : j ∈ S) :
    mass (cell (classMap p H c) (dataWeights p x) j) ≤
      mass (cell (classMap p H c) (dataWeights p (truncated p H x c S)) j) := by
  apply Finset.sum_le_sum
  intro a _
  by_cases hc : classMap p H c a = j
  · simp only [cell, ite_eq_left hc, dataWeights]
    by_cases ha : a ∈ endpointData H
    · rw [endpoint_unchanged p H x c S a ha]
    · have hr : (.inr a : p.Roots ⊕ Data) ∈ retained p H c S := by
        exact (mem_retained_data p H c S a).mpr
          ⟨(ActualZeroPooling.mem_exterior H a).mpr ha, hc ▸ hj⟩
      exact FiniteSubsetTruncation.selected_ge _ _ (retained_subset p H c S) x hx.1 hT _ hr
  · simp only [cell, ite_eq_right hc, le_refl]

end TuranUniversality.StructuralThree.ClockedSamplingTruncation
