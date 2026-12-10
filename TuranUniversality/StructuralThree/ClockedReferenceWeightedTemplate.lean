module

public import TuranUniversality.StructuralThree.ClockedReferenceTemplateBounds

@[expose] public section

/-! # Reference templates at independent original weights

The reference role map may be chosen using a perturbed sampler weighting.
Its edit is evaluated at any original probability weighting, retaining
the actual whole inner graph and paying only the original normalization deficit.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedReferenceWeightedTemplate

open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedSampledHeavyClasses RootedGraphSplit
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (t : ℝ)
  {β : BinaryWord} (A : History p β)
  (e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit)) (phase : Bool)

local notation "T" => ClockedReferenceRoles.outerTemplate p H x c S t A e phase
local notation "ρ" => ClockedReferenceRoles.role p H x c S t A e

theorem full_edit_le_outer_add_deficit
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (y : p.Roots ⊕ Data → ℝ) (hy : ProbabilityWeights y)
    (hpayload : ∀ v,ρ v = .inr (.inl CylinderPhysicalModel.payload) ↔
      v ∈ (endpointData H).image Sum.inr) :
    (H.edgeSymmDifference (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial y ≤
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial y +
        (ClockedClosedCore.densityScore p β - H.edgePolynomial y) := by
  have ht := H.edgePolynomial_symmDifference_triangle (ClockedCompletionLoss.normalized p H)
    (p.historyRoleTemplate β A phase ρ (inner H)) y hy.1
  have hn : (H.edgeSymmDifference (ClockedCompletionLoss.normalized p H)).edgePolynomial y =
      ClockedCompletionLoss.normalizationLoss p H y := by
    rw [RGraph.edgeSymmDifference_eq_difference (ClockedCompletionLoss.edges_subset_normalized p H),
      RGraph.edgeDifference_polynomial _ _ (ClockedCompletionLoss.edges_subset_normalized p H),
      ClockedCompletionLoss.normalizationLoss_eq]
  rw [hn] at ht
  have hl := (ClockedCompletionLoss.losses_le_deficit p β (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A).le (ClockedHaltingLosses.decorated_bound p β A)
    H hH y hy).2.2
  have ho : ((ClockedCompletionLoss.normalized p H).edgeSymmDifference
      (p.historyRoleTemplate β A phase ρ (inner H))).edgePolynomial y ≤
      ((ClockedRawLaw.outerGraph p H).edgeSymmDifference T).edgePolynomial y := by
    rw [ClockedReferenceTemplateBounds.full_template_eq p H x c S t A e phase hpayload]
    exact ClockedReferenceTemplateBounds.union_edit_le (ClockedRawLaw.outerGraph p H) T (inner H) y hy.1
  linarith

end TuranUniversality.StructuralThree.ClockedReferenceWeightedTemplate
