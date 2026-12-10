module

public import TuranUniversality.StructuralThree.ClockedReferenceRoles
public import TuranUniversality.StructuralThree.ClassKernelLoss
public import TuranUniversality.StructuralThree.NeutralRoleRepetitions
public import TuranUniversality.StructuralThree.ClockedRoleTemplateLimits
public import TuranUniversality.StructuralThree.ClockedCompletionLoss
public import TuranUniversality.StructuralThree.SaturatedOriginalEdit

@[expose] public section

/-! # Original reference templates: class loss and preservation of the whole inner graph -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedReferenceTemplateBounds

open scoped BigOperators Classical symmDiff
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples ClockedSampledHeavyClasses RootedGraphSplit
  ClassRepresentativeSampling IndependentVectorSampling ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (t : ℝ)
  {β : BinaryWord} (A : History p β)
  (e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit)) (phase : Bool)

local notation "T" => ClockedReferenceRoles.outerTemplate p H x c S t A e phase
local notation "ρ" => ClockedReferenceRoles.role p H x c S t A e
local notation "M" => macroClasses p H x c S t
local notation "C" => classMap p H c

theorem macro_kernel_zero (z : p.Roots → ℝ) (a b : Data)
    (hab : C a = C b) (ha : C a ∈ M) : kernel T z a b = 0 := by
  apply ClassKernelLoss.kernel_zero_of_role_count
    (CompletedRolePattern.pattern (presentation p A phase)) ρ z a b
    (ClockedReferenceRoles.role_eq_of_class_eq_of_macro p H x c S t A e a b ha hab)
  intro m hm
  rw [ClockedReferenceRoles.role_data,ClockedReferenceRoles.dataRole_of_macro p H x c S t A e a ha]
  cases hrole : e ⟨C a,ha⟩ with
  | inl i =>
    exact CompletedRolePattern.pattern_repeatOnly (presentation p A phase) m hm
      (.inr (.inl i)) (CompletedRolePattern.core_not_reservoirRoles i)
  | inr q =>
    exact p.historyRolePattern_neutral_count β A phase m hm

theorem within_le (hx : ProbabilityWeights x) (ω : ℝ) (hω : 0 ≤ ω)
    (hsmall : ∀ j,j ∉ M → mass (cell C (dataWeights p x) j) ≤ ω) :
    withinQuadratic C (kernel T (fun r => x (.inl r))) (dataWeights p x) ≤ ω/2 := by
  have hp : ProbabilityWeights (Sum.elim (fun r => x (.inl r)) (dataWeights p x)) := by
    convert hx using 1
    funext v
    cases v <;> rfl
  apply ClassKernelLoss.within_le_of_small_classes C _ (dataWeights p x)
    (fun a => hx.1 (.inr a)) _ M ω hω
  · exact ActualClusterErrors.kernel_le_one_probability T (fun r => x (.inl r)) (dataWeights p x)
      hp
  · exact macro_kernel_zero p H x c S t A e phase (fun r => x (.inl r))
  · exact hsmall
  · exact ClassSamplingOuterEdit.data_mass_le_one (fun r => x (.inl r)) (dataWeights p x)
      hp

theorem full_template_eq (hpayload : ∀ v,ρ v = .inr (.inl CylinderPhysicalModel.payload) ↔
    v ∈ (endpointData H).image Sum.inr) :
    p.historyRoleTemplate β A phase ρ (inner H) = ProtectedPayloadGraph.union T (inner H) := by
  have hi : (inner H).keepVertices
      (Finset.univ.filter (fun v => ρ v = Sum.inr (Sum.inl CylinderPhysicalModel.payload))) = inner H := by
    apply RGraph.ext
    ext q
    rw [RGraph.mem_keepVertices]
    constructor
    · exact And.left
    · intro hq
      refine ⟨hq,?_⟩
      intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(hpayload a).mpr ?_⟩
      rw [endpointData_eq]
      exact (InnerEndpoints.mem_endpoints _ _).mpr ⟨q,hq,ha⟩
  change ProtectedPayloadGraph.union T _ = _
  rw [hi]

theorem union_edit_le {V : Type*} [DecidableEq V] (G K J : RGraph V 3)
    (y : V → ℝ) (hy : ∀ v,0 ≤ y v) :
    ((ProtectedPayloadGraph.union G J).edgeSymmDifference
      (ProtectedPayloadGraph.union K J)).edgePolynomial y ≤
      (G.edgeSymmDifference K).edgePolynomial y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    change q ∈ (G.edges ∪ J.edges) ∆ (K.edges ∪ J.edges) at hq
    change q ∈ G.edges ∆ K.edges
    simp only [Finset.mem_symmDiff,Finset.mem_union] at hq ⊢
    tauto
  · exact fun q _ _ => Finset.prod_nonneg fun a _ => hy a

theorem normalized_edit_le_outer (hpayload : ∀ v,ρ v = .inr (.inl CylinderPhysicalModel.payload) ↔
    v ∈ (endpointData H).image Sum.inr) (hx : ∀ v,0 ≤ x v) :
    ((ClockedCompletionLoss.normalized p H).edgeSymmDifference
      (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial x ≤
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial x := by
  rw [full_template_eq p H x c S t A e phase hpayload]
  exact union_edit_le (ClockedRawLaw.outerGraph p H) T (inner H) x hx

theorem full_edit_le_outer_add_deficit
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (hx : ProbabilityWeights x)
    (hpayload : ∀ v,ρ v = .inr (.inl CylinderPhysicalModel.payload) ↔
      v ∈ (endpointData H).image Sum.inr) :
    (H.edgeSymmDifference (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial x ≤
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial x +
        (ClockedClosedCore.densityScore p β - H.edgePolynomial x) := by
  have ht := H.edgePolynomial_symmDifference_triangle (ClockedCompletionLoss.normalized p H)
    (p.historyRoleTemplate β A phase ρ (inner H)) x hx.1
  have hn : (H.edgeSymmDifference (ClockedCompletionLoss.normalized p H)).edgePolynomial x =
      ClockedCompletionLoss.normalizationLoss p H x := by
    rw [RGraph.edgeSymmDifference_eq_difference (ClockedCompletionLoss.edges_subset_normalized p H),
      RGraph.edgeDifference_polynomial _ _ (ClockedCompletionLoss.edges_subset_normalized p H),
      ClockedCompletionLoss.normalizationLoss_eq]
  rw [hn] at ht
  have hl := (ClockedCompletionLoss.losses_le_deficit p β (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A).le (ClockedHaltingLosses.decorated_bound p β A)
    H hH x hx).2.2
  have ho := normalized_edit_le_outer p H x c S t A e phase hpayload hx.1
  linarith

end TuranUniversality.StructuralThree.ClockedReferenceTemplateBounds
