module

public import TuranUniversality.StructuralThree.ClockedClosedCoreAtoms
public import TuranUniversality.StructuralThree.ClockedResultAmbiguity
public import TuranUniversality.StructuralThree.ActualCandidateNormalization

/-!
# Closed canonical cores in actual terminal reduction outcomes

The declaration normalization is the literal division by one minus the
original ambiguous mass.  Both its weights and its map to the original
terminal carrier are explicit.  Positive score therefore gives a true
canonical injection, with the original score deficit paying for ambiguity,
the exterior physical defect, and the inner coefficient gap.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ActualCandidatePartition ActualDeclaredNormalization AmbiguityDeletion ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β

abbrev Carrier := OrdinaryDeclaredReduction.DeclaredCarrier term init seed P p.scalar rules R

noncomputable def graph := OrdinaryDeclaredReduction.graph term init seed P p.scalar rules R

noncomputable def declaredKind := OrdinaryDeclaredReduction.declaredKind term init seed P p.scalar rules R

noncomputable def ambiguity : ℝ :=
  ambiguousMass E (OrdinaryDecoratedSupport.graph R) (OrdinaryDecoratedSupport.dataWeight R)

noncomputable def rootWeight : p.Roots → ℝ :=
  normalize (OrdinaryDecoratedSupport.rootWeight R) (ambiguity p β R)

noncomputable def dataWeight : Carrier p β R → ℝ :=
  normalize (fun a : Carrier p β R => OrdinaryDecoratedSupport.dataWeight R a.val) (ambiguity p β R)

def toOriginal : Carrier p β R ↪ Data :=
  ⟨fun a => a.val.val, Subtype.val_injective.comp Subtype.val_injective⟩

theorem graph_isOuter : RootShadow.IsOuter (graph p β R) :=
  OrdinaryDeclaredReduction.graph_isOuter term init seed P p.scalar rules R

theorem graph_free : RootedGraphPatterns.Free (p.rootedFamily β) (graph p β R) :=
  OrdinaryDeclaredReduction.graph_free term init seed P p.scalar rules R

theorem graph_covered : DecodedMatchingExtraction.Covered (outer (graph p β R)) Finset.univ :=
  OrdinaryDeclaredReduction.graph_covered term init seed P p.scalar rules R

theorem graph_declared (a : Carrier p β R) :
    GuardedRootCode.candidates E (outer (graph p β R)) a = {declaredKind p β R a} :=
  OrdinaryDeclaredReduction.graph_declared term init seed P p.scalar rules R a

theorem ambiguity_nonneg : 0 ≤ ambiguity p β R :=
  Finset.sum_nonneg fun a _ => R.terminal.probability.1 (.inr a.val.val)

theorem ambiguity_eq_original : ambiguity p β R =
    ambiguousMass E R.outerGraph (fun a => R.terminal.weights (.inr a)) :=
  ActualCandidateMass.support_ambiguous R

noncomputable def declaredScore (a : Carrier p β R) : ℝ :=
  StructuralDecoratedCylinder.score (graph p β R) (rootWeight p β R) (dataWeight p β R) R.coefficient a

theorem normalize_of_gain (hgain : p.scalar.macroMaximum < R.score) :
    ambiguity p β R < 1 ∧ ∃ a : Carrier p β R,
      R.terminal.active = some (toOriginal p β R a) ∧
      ProbabilityWeights (Sum.elim (rootWeight p β R) (dataWeight p β R)) ∧
      GuardedRootCode.candidates E (outer (graph p β R)) a = {payload term} ∧
      p.scalar.ambiguityGap * ambiguity p β R ≤ declaredScore p β R a - R.score ∧
      R.score ≤ declaredScore p β R a := by
  let G := OrdinaryDecoratedSupport.graph R
  obtain ⟨active, hscore, hsource⟩ := OrdinaryDeclaredReduction.exists_supported_active R
  have hG := OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive term init seed rules)
  have hC := StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
  have hL := StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC
  have hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty := by
    intro a
    rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates]
    exact R.model.code_legal a.val
  have hgain' : p.scalar.macroMaximum < coarseScore G R.coefficient active
      (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R) := by
    rwa [← hscore]
  have hn := normalize_of_positive_gain term init seed P p.scalar p.modules G
    (OrdinaryDecoratedSupport.isOuter R) hL (OrdinaryDecoratedSupport.covered R) hlegal
    OrdinaryConcreteDeclaredReduction.epsilon (2 * p.moduleHalf) p.thresholds.ambiguity
    (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R)
    R.coefficient ConcreteInnerGap.uniformUpper active (OrdinaryDecoratedSupport.probability R)
    ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (R.coefficient_le_density.trans (innerCoefficient_le β)) hgain'
  obtain ⟨a, ha, hprob, hgap⟩ := gap_of_positive_gain term init seed P p.scalar p.modules G
    (OrdinaryDecoratedSupport.isOuter R) hL (OrdinaryDecoratedSupport.covered R) hlegal
    OrdinaryConcreteDeclaredReduction.epsilon (2 * p.moduleHalf) p.thresholds.ambiguity
    (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R)
    R.coefficient ConcreteInnerGap.uniformUpper active (OrdinaryDecoratedSupport.probability R)
    ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (R.coefficient_le_density.trans (innerCoefficient_le β)) hgain'
  have hact : R.terminal.active = some (toOriginal p β R a) := hsource a.val ha
  have hs : GuardedRootCode.candidates E R.outerGraph (toOriginal p β R a) =
      {declaredKind p β R a} := by
    have hh := candidates_declared E G a
    rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates] at hh
    exact hh
  have hpay := R.active_declared_payload (toOriginal p β R a) hact _ hs
  have hk : declaredKind p β R a = payload term := Finset.singleton_inj.mp (hs.symm.trans hpay)
  have hpay' : GuardedRootCode.candidates E (outer (graph p β R)) a = {payload term} := by
    rw [graph_declared, hk]
  rw [← hscore] at hgap
  change p.scalar.ambiguityGap * ambiguity p β R ≤ declaredScore p β R a - R.score at hgap
  have hmono : R.score ≤ declaredScore p β R a := by
    have hp := p.scalar.ambiguityGap_pos OrdinaryConcreteDeclaredReduction.epsilon
      (2 * p.moduleHalf) p.thresholds.ambiguity
    have hnonneg := mul_nonneg hp.le (ambiguity_nonneg p β R)
    linarith
  exact ⟨hn.1, a, hact, hprob, hpay', hgap, hmono⟩

abbrev Comparison (A : History p β) (phase : Bool) (a : Carrier p β R) :=
  ClockedClosedCore.Comparison p β (graph p β R) (graph_free p β R) (graph_covered p β R)
    A phase (declaredKind p β R) (rootWeight p β R) (dataWeight p β R) a R.coefficient

theorem exists_comparison_of_gain (A : History p β) (hgain : p.scalar.macroMaximum < R.score) :
    ∃ a : Carrier p β R, ∃ phase : Bool, ∃ Q : Comparison p β R A phase a,
      ambiguity p β R < 1 ∧ R.terminal.active = some (toOriginal p β R a) ∧
      ProbabilityWeights (Sum.elim (rootWeight p β R) (dataWeight p β R)) ∧
      Q.ExactExterior (ClockedClosedCore.moduleDefect p β (graph p β R)
        (graph_free p β R) (graph_covered p β R)) ∧
      ClockedExteriorAtoms.AnchorsZero p β (graph p β R) (graph_free p β R) (graph_covered p β R)
        Q.exteriorWeights ∧
      p.scalar.ambiguityGap * ambiguity p β R ≤ densityScore p β - R.score ∧
      ClockedDeclaredMargins.gamma p * ClockedNonhaltingDefect.defect p β (graph p β R)
        (graph_free p β R) (graph_covered p β R) Q.exteriorWeights ≤ densityScore p β - R.score ∧
      (ClockedCompletedUpper.innerCoefficient β - R.coefficient) * (dataWeight p β R a)^3 ≤
        densityScore p β - R.score ∧
      R.score ≤ completedScore p A phase Q.weights ∧ completedScore p A phase Q.weights ≤ densityScore p β := by
  obtain ⟨hw, a, hact, hprob, hpay, hgap, hmono⟩ := normalize_of_gain p β R hgain
  obtain ⟨phase, Q, hclosed, hanchor, hbudget, hcoeff, hlower, hupper⟩ :=
    ClockedClosedCore.exists_comparison_of_gain p β (graph p β R) (graph_free p β R) (graph_covered p β R)
      (graph_isOuter p β R) (declaredKind p β R) (graph_declared p β R) A
      (rootWeight p β R) (dataWeight p β R) a R.coefficient hprob hpay R.coefficient_le_density
      (hgain.trans_le hmono)
  refine ⟨a, phase, Q, hw, hact, hprob, hclosed, hanchor, ?_, ?_, ?_, hmono.trans hlower, hupper⟩
  · exact hgap.trans (sub_le_sub_right (hlower.trans hupper) _)
  · exact hbudget.trans (sub_le_sub_left hmono _)
  · exact hcoeff.trans (sub_le_sub_left hmono _)

end TuranUniversality.StructuralThree.ClockedResultClosedCore
