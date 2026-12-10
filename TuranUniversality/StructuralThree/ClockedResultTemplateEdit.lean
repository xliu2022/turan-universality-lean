module

public import TuranUniversality.StructuralThree.ClockedPhysicalTemplate
public import TuranUniversality.StructuralThree.ClockedResultPhysicalCompletion
public import TuranUniversality.StructuralThree.ClockedResultStability
public import TuranUniversality.StructuralThree.ClockedCoveredExtras
public import TuranUniversality.StructuralThree.SaturatedOriginalEdit

/-!
# Terminal leaves approach their actual canonical core template

All weights in the final edit estimate are the original terminal weights
on the literal declared support.  The graph retains every root and every
remaining data vertex, and its complete edge palette is identified with
the canonical isolated-reservoir extension.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ClockedResultAmbiguity ClockedResultStability

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable {p : Parameters} {β : BinaryWord}
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  {R : ReductionResult p β (Data := Data)} {A : History p β}
  (C : Selection p β R A)

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hCaus" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock
  rules (graph p β R) (graph_free p β R)
local notation "hLoc" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock
  (graph p β R) hCaus

noncomputable def physicalPatch : RGraph (p.Roots ⊕ Carrier p β R) 3 :=
  ClockedPhysicalTemplate.patch p β (graph p β R) (graph_free p β R) (graph_covered p β R)
    (declaredKind p β R) (graph_declared p β R) A C.phase
    (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison

noncomputable def templateEquiv :=
  ClockedPhysicalTemplate.rootEquiv p β (graph p β R) (graph_free p β R) (graph_covered p β R)
    (declaredKind p β R) A C.phase (rootWeight p β R) (dataWeight p β R)
    C.active R.coefficient C.comparison

noncomputable def physicalTemplate :=
  ClockedPhysicalTemplate.template p β (graph p β R) (graph_free p β R) (graph_covered p β R)
    (declaredKind p β R) A C.phase (rootWeight p β R) (dataWeight p β R)
    C.active R.coefficient C.comparison

variable (hC : C.HasBounds)

include hC in
theorem physicalPatch_pullback_eq :
    C.physicalPatch.pullback C.templateEquiv.toEmbedding = C.physicalTemplate.graph :=
  ClockedPhysicalTemplate.patch_pullback_eq p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) (declaredKind p β R) (graph_declared p β R) A C.phase
    (rootWeight p β R) (dataWeight p β R) C.active R.coefficient C.comparison
    (graph_isOuter p β R) (C.closed hC)

include hC in
theorem physicalPatch_edit_le_of_deficit (hgain : p.scalar.macroMaximum < R.score)
    (ω : ℝ) (hω : 0 < ω)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ω) :
    ((graph p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
      (Sum.elim (rootWeight p β R) (dataWeight p β R)) ≤ densityScore p β - R.score + 2*ω := by
  have hdom : ∀ e d, d ∈ (modules term init seed e).domain (typePartition (declaredKind p β R)) →
      PhysicalSubcoreExterior.outsideWeight (Finset.univ.image C.comparison.embedding)
        (dataWeight p β R) d ≤ ω := by
    intro e d hd
    apply le_of_lt (exterior_indexed_lt_of_deficit p β A R C hC ω hω hsmall d
      (declaredKind p β R d) (graph_declared p β R d) ?_)
    intro he
    have hm := (ActualModuleLinkBounds.mem_domain term init seed (declaredKind p β R) e d).mp hd
    exact ClockedCoveredExtras.neutral_not_domain p e (he ▸ hm)
  have he := ActualPhysicalPatch.edge_edit_le_probability term init seed P p.scalar
    (graph p β R) hLoc (graph_covered p β R) (declaredKind p β R) (graph_declared p β R)
    (Finset.univ.image C.comparison.embedding) (rootWeight p β R) (dataWeight p β R)
    ω hω.le (C.normalized_probability hC) hdom
  change ((physicalCompletion p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
    (Sum.elim (rootWeight p β R) (dataWeight p β R)) ≤ 2*ω at he
  have hl : ((graph p β R).edgeSymmDifference (physicalCompletion p β R)).edgePolynomial
      (Sum.elim (rootWeight p β R) (dataWeight p β R)) = physicalCompletionLoss p β R := by
    rw [RGraph.edgeSymmDifference_eq_difference (physicalCompletion_subset p β R)]
    rfl
  have ht := (graph p β R).edgePolynomial_symmDifference_triangle (physicalCompletion p β R)
    C.physicalPatch (Sum.elim (rootWeight p β R) (dataWeight p β R))
    (C.normalized_probability hC).1
  rw [hl] at ht
  exact ht.trans (add_le_add (physicalCompletionLoss_le_deficit p β R A C hC hgain) he)

include hC in
/-- Original terminal weights, with no replacement by the maximizing weights. -/
theorem original_physicalPatch_edit_le_of_deficit (hgain : p.scalar.macroMaximum < R.score)
    (ω : ℝ) (hω : 0 < ω)
    (hsmall : densityScore p β - R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p ω) :
    ((graph p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
      (originalDeclaredWeight p β R) ≤ densityScore p β - R.score + 2*ω := by
  apply le_trans _ (C.physicalPatch_edit_le_of_deficit hC hgain ω hω hsmall)
  apply Finset.sum_le_sum
  intro e _
  exact Finset.prod_le_prod₀ (fun v _ => originalDeclaredWeight_nonneg p β R v)
    (fun v _ => originalDeclaredWeight_le_normalized p β R (C.retained hC) v)

end TuranUniversality.StructuralThree.ClockedResultClosedCore.Selection
