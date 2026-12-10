module

public import TuranUniversality.StructuralThree.ClockedCoveredAmbiguity
public import TuranUniversality.StructuralThree.ActualCandidateNormalization

/-!
# Actual covered-host margins before and after declaration deletion

The literal graph score is bounded by the scalar localization cap.  The
fixed catalogue thresholds give strict margins in the normalized declared
graph.  Exact retained-mass identities then recover margins in the original
covered graph whenever at most one half of its mass is ambiguous.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedCoveredMargins

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  Weighted StructuralPhysicalTypes RootedGraphSplit ActualCandidatePartition
  ActualDeclaredNormalization AmbiguityDeletion

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
  (hp : ProbabilityWeights (Sum.elim z x))
  (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)

include houter hG hcover hp hκ in
theorem normalized_margins_of_gain
    (hgain : p.scalar.macroMaximum < coarseScore G κ active z x) :
    (∀ r, 15 / (16 * (Fintype.card p.Roots : ℝ)) <
      z r / (1 - ambiguousMass (codePairs p.scalar.codes) G x)) ∧
    (∀ A : p.PhysicalKinds, 7 / (16 * (Fintype.card p.Roots : ℝ)) <
      ActualCandidateMass.mass (codePairs p.scalar.codes) G (fun C => C = {A}) x /
        (1 - ambiguousMass (codePairs p.scalar.codes) G x)) := by
  let E := codePairs p.scalar.codes
  let w := ambiguousMass E G x
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G).mp hG
  have hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty := by
    intro a
    simpa only [RootedDataRestriction.outer_eq G houter] using hm.code_legal a
  have hcausal := StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G hG
  have hlocal := StructuralCausalRules.local_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock G hcausal
  obtain ⟨_, hprob, a, _, _, hscore⟩ := normalize_of_positive_gain
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β)) p.scalar p.modules
    G houter hlocal hcover hlegal OrdinaryConcreteDeclaredReduction.epsilon
    (2 * p.moduleHalf) p.thresholds.ambiguity z x κ ConcreteInnerGap.uniformUpper active hp
    ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) hgain
  let G' := declaredGraph E G
  let z' := normalize z w
  let x' := normalize (fun d : Declared E G => x d.val) w
  have hlocal' := declared_free E G _ hlocal
  have hz : ∀ r, 0 ≤ z' r := fun r => hprob.1 (.inl r)
  have hx : ∀ d, 0 ≤ x' d := fun d => hprob.1 (.inr d)
  have hmass : rootMass z' + (typeMass ((typePartition (kind E G)).mass x') + 0) = 1 := by
    rw [typeMass_mass, add_zero]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rootMass] using hprob.2
  have hcap := StructuralScoreLocalization.score_le_cappedScore
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) p.scalar (decodeGraph (forbiddenCompiler β)) p.modules
    G' (declared_isOuter E G houter) hlocal' (declared_covered E G houter hcover)
    (kind E G) (declared_candidates E G) z' x' κ ConcreteInnerGap.uniformUpper
    OrdinaryConcreteDeclaredReduction.epsilon a hz hx ConcreteInnerGap.uniformUpper_bounds.1.le
    (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) OrdinaryConcreteDeclaredReduction.uniformUpper_le
  have hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G' z' x' κ a :=
    (sub_le_self _ (by positivity)).trans (hgain.le.trans hscore)
  have hmargin := p.scalar.pointwise_strict_margins_near_maximum z'
    ((typePartition (kind E G)).mass x') 0 0 OrdinaryConcreteDeclaredReduction.epsilon
    (StructuralDecoratedCylinder.score G' z' x' κ a) (2 * p.moduleHalf)
    p.thresholds.ambiguity.kinds_pos hz (StructuralThree.mass_nonneg (kind E G) x' hx)
    (by norm_num) (by norm_num) hmass p.thresholds.ambiguity.epsilon_pos
    p.thresholds.ambiguity.epsilon_mass p.thresholds.ambiguity.module_bound
    p.thresholds.ambiguity.reference_size p.thresholds.ambiguity.localization_size
    p.thresholds.ambiguity.quartic_size hcap hnear p.thresholds.root_size p.thresholds.type_size
  refine ⟨fun r => (hmargin.1 r).1, fun A => ?_⟩
  have h := (hmargin.2 A).1
  change 7 / (16 * (Fintype.card p.Roots : ℝ)) <
    (typePartition (kind E G)).mass (normalize (fun d : Declared E G => x d.val) w) A at h
  rwa [ActualCandidateNormalization.normalized_mass] at h

include houter hG hcover hp hκ in
theorem retained_margins_of_gain
    (hgain : p.scalar.macroMaximum < coarseScore G κ active z x)
    (hw : ambiguousMass (codePairs p.scalar.codes) G x ≤ 1 / 2) :
    (∀ r, 15 / (32 * (Fintype.card p.Roots : ℝ)) < z r) ∧
    (∀ A : p.PhysicalKinds, 7 / (32 * (Fintype.card p.Roots : ℝ)) <
      ActualCandidateMass.mass (codePairs p.scalar.codes) G (fun C => C = {A}) x) := by
  have hm := normalized_margins_of_gain p β G houter hG hcover z x κ active hp hκ hgain
  have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have hd : 0 < 1 - ambiguousMass (codePairs p.scalar.codes) G x := by linarith
  constructor
  · intro r
    have hr := (lt_div_iff₀ hd).mp (hm.1 r)
    have hc : 15 / (32 * (Fintype.card p.Roots : ℝ)) =
        (15 / (16 * (Fintype.card p.Roots : ℝ))) / 2 := by ring
    rw [hc]
    have hcpos : 0 < 15 / (16 * (Fintype.card p.Roots : ℝ)) := by positivity
    nlinarith
  · intro A
    have hr := (lt_div_iff₀ hd).mp (hm.2 A)
    have hc : 7 / (32 * (Fintype.card p.Roots : ℝ)) =
        (7 / (16 * (Fintype.card p.Roots : ℝ))) / 2 := by ring
    rw [hc]
    have hcpos : 0 < 7 / (16 * (Fintype.card p.Roots : ℝ)) := by positivity
    nlinarith

end TuranUniversality.StructuralThree.ClockedCoveredMargins
