module

public import TuranUniversality.StructuralThree.ClockedPhysicalCompletion
public import TuranUniversality.StructuralThree.ClockedResultSelection

/-!
# Actual terminal leaves have vanishing physical saturation loss

The added edges are on the literal declared positive-support carrier.
Both the normalized and original weights of these missing edges are
bounded by the deficit of the original terminal result.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

noncomputable def physicalCompletion : RGraph (p.Roots ⊕ Carrier p β R) 3 :=
  ClockedPhysicalCompletion.graph p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R)

theorem physicalCompletion_subset : (graph p β R).edges ⊆ (physicalCompletion p β R).edges :=
  ClockedPhysicalCompletion.edges_subset p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R)

noncomputable def physicalCompletionLoss : ℝ :=
  (physicalCompletion p β R).missingEdgeWeight (graph p β R)
    (Sum.elim (rootWeight p β R) (dataWeight p β R))

noncomputable def originalDeclaredWeight : p.Roots ⊕ Carrier p β R → ℝ :=
  Sum.elim (fun r => R.terminal.weights (.inl r))
    (fun d => R.terminal.weights (.inr (toOriginal p β R d)))

noncomputable def originalPhysicalCompletionLoss : ℝ :=
  (physicalCompletion p β R).missingEdgeWeight (graph p β R) (originalDeclaredWeight p β R)

theorem originalDeclaredWeight_nonneg (v : p.Roots ⊕ Carrier p β R) :
    0 ≤ originalDeclaredWeight p β R v := by
  cases v with
  | inl r => exact R.terminal.probability.1 (.inl r)
  | inr d => exact R.terminal.probability.1 (.inr (toOriginal p β R d))

theorem originalDeclaredWeight_le_normalized (hw : ambiguity p β R < 1)
    (v : p.Roots ⊕ Carrier p β R) :
    originalDeclaredWeight p β R v ≤ Sum.elim (rootWeight p β R) (dataWeight p β R) v := by
  have hpos := sub_pos.mpr hw
  have hn := originalDeclaredWeight_nonneg p β R v
  have he : Sum.elim (rootWeight p β R) (dataWeight p β R) v =
      originalDeclaredWeight p β R v / (1 - ambiguity p β R) := by
    cases v <;> rfl
  rw [he]
  apply (le_div_iff₀ hpos).mpr
  nlinarith [mul_nonneg hn (ambiguity_nonneg p β R)]

theorem originalPhysicalCompletionLoss_nonneg : 0 ≤ originalPhysicalCompletionLoss p β R :=
  RGraph.missingEdgeWeight_nonneg _ _ _ (originalDeclaredWeight_nonneg p β R)

theorem originalPhysicalCompletionLoss_le (hw : ambiguity p β R < 1) :
    originalPhysicalCompletionLoss p β R ≤ physicalCompletionLoss p β R := by
  apply Finset.sum_le_sum
  intro e _
  exact Finset.prod_le_prod₀ (fun v _ => originalDeclaredWeight_nonneg p β R v)
    (fun v _ => originalDeclaredWeight_le_normalized p β R hw v)

variable (A : History p β) (C : Selection p β R A) (hC : C.HasBounds)

include hC in
theorem selected_declaredScore_ge (hgain : p.scalar.macroMaximum < R.score) :
    R.score ≤ declaredScore p β R C.active := by
  obtain ⟨_, a, hactive, _, _, _, hmono⟩ := normalize_of_gain p β R hgain
  have ha : a = C.active := (toOriginal p β R).injective
    (Option.some.inj (hactive.symm.trans (C.original_active hC)))
  simpa only [ha] using hmono

include hC in
theorem physicalCompletionLoss_le_deficit (hgain : p.scalar.macroMaximum < R.score) :
    physicalCompletionLoss p β R ≤ densityScore p β - R.score := by
  have h := ClockedPhysicalCompletion.loss_le_deficit p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R) (graph_isOuter p β R)
    A C.phase (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison
    (C.normalized_probability hC) R.coefficient_le_density
  exact h.trans (sub_le_sub_left (selected_declaredScore_ge p β R A C hC hgain) _)

include hC in
theorem originalPhysicalCompletionLoss_le_deficit (hgain : p.scalar.macroMaximum < R.score) :
    originalPhysicalCompletionLoss p β R ≤ densityScore p β - R.score :=
  (originalPhysicalCompletionLoss_le p β R (C.retained hC)).trans
    (physicalCompletionLoss_le_deficit p β R A C hC hgain)

end TuranUniversality.StructuralThree.ClockedResultClosedCore
