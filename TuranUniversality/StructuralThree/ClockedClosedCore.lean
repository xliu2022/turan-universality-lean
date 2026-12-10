module

public import TuranUniversality.StructuralThree.StructuralClockedClosedGain
public import TuranUniversality.StructuralThree.ClockedExactDensity
public import TuranUniversality.StructuralThree.ClockedExteriorLimits

/-!
# A positive actual score retains its canonical core and quantitative losses

The upper value is the density of the actual primitive-recursive ordinary
family divided by six.  Every scalar gate, module coefficient bound,
canonical history identification, and closed-component equality is
discharged for the fixed construction.  The remaining defect is exactly
the defect of the unchanged exterior weights.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  CompletedProfile StructuralPhysicalTypes RootedGraphSplit ClockedDeclaredMargins

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def densityScore (p : Parameters) (β : BinaryWord) : ℝ :=
  familyTuranDensity (ClockedOrdinaryCompiler.family p β) / 6

theorem completed_le_densityScore (p : Parameters) (β : BinaryWord) (A : History p β)
    (phase : Bool) (w : ProfileCoord A → ℝ) (hw : ProbabilityWeights w) :
    completedScore p A phase w ≤ densityScore p β := by
  have h := ClockedExactDensity.completed_score_le_compiled_density p β A phase w hw
  unfold densityScore
  linarith

theorem macro_lt_densityScore (p : Parameters) (β : BinaryWord) (A : History p β) :
    p.scalar.macroMaximum < densityScore p β := by
  obtain ⟨v, F, _, hgain, _, hd, _⟩ := ClockedExactDensity.exists_optimizers_exact_density.{0} p β A
  unfold densityScore
  rw [hd]
  linarith

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC

noncomputable def moduleDefect (x : Data → ℝ) : Module → ℝ :=
  StructuralPhysicalDefect.moduleDefect term init seed P E p.scalar.rootBlock G hL Finset.univ hcover x

abbrev Comparison (A : History p β) (phase : Bool) (kind : Data → p.PhysicalKinds)
    (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ) :=
  ActualCoreComparison.Witness (presentation p A phase) CylinderPhysicalModel.payload kind a z x κ
    (StructuralDecoratedCylinder.score G z x κ a) (moduleDefect p β G hG hcover x)

variable (houter : RootShadow.IsOuter G) (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})
  (A : History p β) (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (hp : ProbabilityWeights (Sum.elim z x))
  (hpay : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a =
    {payload (StructuralClockedMachine.terminal p.padding)})
  (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)

include houter hdecl hp hpay hκ in
/-- The genuine canonical comparison and its actual exterior are both
supplied by the original graph.  No closure, optimization, or additional
machine-correctness premise is required. -/
theorem exists_comparison_of_gain
    (hgain : p.scalar.macroMaximum < StructuralDecoratedCylinder.score G z x κ a) :
    ∃ phase : Bool, ∃ Q : Comparison p β G hG hcover A phase kind z x a κ,
      Q.ExactExterior (moduleDefect p β G hG hcover) ∧
      ClockedExteriorAtoms.AnchorsZero p β G hG hcover Q.exteriorWeights ∧
      gamma p * ClockedNonhaltingDefect.defect p β G hG hcover Q.exteriorWeights ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      (ClockedCompletedUpper.innerCoefficient β - κ) * (x a)^3 ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      StructuralDecoratedCylinder.score G z x κ a ≤ completedScore p A phase Q.weights ∧
      completedScore p A phase Q.weights ≤ densityScore p β := by
  obtain ⟨phase, Q, hclosed, hanchor⟩ :=
    StructuralClockedClosedGain.witness_of_gain_at_thresholds
      (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β)) P p.scalar p.modules
      G houter hG hcover kind hdecl A
      OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
      (2 * p.moduleHalf) (2 * p.moduleHalf) p.thresholds z x a hp hpay κ
      ConcreteInnerGap.uniformUpper_bounds.1.le (hκ.trans (innerCoefficient_le β))
      OrdinaryConcreteDeclaredReduction.uniformUpper_le hgain
  have hprob := Q.probability hp
  have hupper := completed_le_densityScore p β A phase Q.weights hprob
  have hmono := score_mono_coefficient (presentation p A phase) CylinderPhysicalModel.payload
    κ (ClockedCompletedUpper.innerCoefficient β) hκ Q.weights hprob
  have hκupper : score (presentation p A phase) CylinderPhysicalModel.payload κ Q.weights ≤ densityScore p β :=
    hmono.trans hupper
  have hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ a := by
    have hn : (0 : ℝ) ≤ 1 / (Fintype.card p.Roots : ℝ)^3 := by positivity
    linarith
  have hZ := (mass_and_block_bounds p β G houter hG hcover kind hdecl z x a κ hp hκ hnear).2
  have he := Q.exterior_defect_le_deficit (moduleDefect p β G hG hcover) (fun _ => rfl)
    hclosed (densityScore p β) (gamma p)
    (fun e => by
      change 2 * gamma p ≤ StructuralActualScore.blockMass p.scalar.rootBlock z e
      linarith [hZ e, gamma_pos p]) hκupper
  change gamma p * (∑ e, StructuralPhysicalDefect.moduleDefect term init seed P E p.scalar.rootBlock
    G hL Finset.univ hcover Q.exteriorWeights e) ≤ _ at he
  rw [StructuralPhysicalDefect.sum_moduleDefect] at he
  refine ⟨phase, Q, hclosed, hanchor, he, ?_, ?_, hupper⟩
  · exact Q.coefficient_gap_le_deficit (ClockedCompletedUpper.innerCoefficient β) (densityScore p β)
      (fun r => hp.1 (.inl r)) hupper
  · exact (Q.score_le (fun r => hp.1 (.inl r))).trans hmono

include houter hdecl hp hpay hκ in
/-- A fixed positive strip below the actual halting density supplies the
same closed comparison, without a separate positive-gain hypothesis. -/
theorem exists_comparison_of_near
    (hnear : densityScore p β - (densityScore p β - p.scalar.macroMaximum) / 2 ≤
      StructuralDecoratedCylinder.score G z x κ a) :
    ∃ phase : Bool, ∃ Q : Comparison p β G hG hcover A phase kind z x a κ,
      Q.ExactExterior (moduleDefect p β G hG hcover) ∧
      ClockedExteriorAtoms.AnchorsZero p β G hG hcover Q.exteriorWeights ∧
      gamma p * ClockedNonhaltingDefect.defect p β G hG hcover Q.exteriorWeights ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      (ClockedCompletedUpper.innerCoefficient β - κ) * (x a)^3 ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      StructuralDecoratedCylinder.score G z x κ a ≤ completedScore p A phase Q.weights ∧
      completedScore p A phase Q.weights ≤ densityScore p β := by
  apply exists_comparison_of_gain p β G hG hcover houter kind hdecl A z x a κ hp hpay hκ
  linarith [macro_lt_densityScore p β A]

end TuranUniversality.StructuralThree.ClockedClosedCore
