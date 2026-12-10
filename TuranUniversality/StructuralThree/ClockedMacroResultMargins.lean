module

public import TuranUniversality.StructuralThree.ClockedCoveredMargins
public import TuranUniversality.StructuralThree.ClockedResultAmbiguity

@[expose] public section

/-! # Original terminal margins near the macro value

Split the actual singleton and ambiguous candidate classes, without
deleting or renormalizing either class. The actual capped-score bound
and fixed scalar localization thresholds give positive original root
weights and singleton class masses already at the macro threshold.
No positive gain or halting hypothesis is needed.
-/

namespace TuranUniversality.StructuralThree.ClockedMacroResultMargins

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  Weighted StructuralPhysicalTypes RootedGraphSplit ActualCandidatePartition
  ActualDeclaredNormalization AmbiguityDeletion ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

noncomputable def threshold (p : Parameters) : ℝ := 1/(Fintype.card p.Roots : ℝ)^3

theorem threshold_pos (p : Parameters) : 0 < threshold p := by
  have hq : (0:ℝ) < Fintype.card p.Roots := by
    exact_mod_cast p.thresholds.ambiguity.roots_pos
  unfold threshold
  positivity

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem covered_margins_of_near
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
    (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
    (hnear : p.scalar.macroMaximum-threshold p ≤ coarseScore G κ active z x) :
    (∀ r,15/(16*(Fintype.card p.Roots : ℝ)) < z r) ∧
    (∀ A : p.PhysicalKinds,7/(16*(Fintype.card p.Roots : ℝ)) <
      ActualCandidateMass.mass (codePairs p.scalar.codes) G (fun C => C = {A}) x) := by
  let E := codePairs p.scalar.codes
  let H := splitGraph E G
  let d : Declared E G → ℝ := fun a => x a.val
  let b : Ambiguous E G → ℝ := fun a => x a.val
  let act := active.map (equiv E G).symm
  have hz : ∀ r,0 ≤ z r := fun r => hp.1 (.inl r)
  have hd : ∀ a,0 ≤ d a := fun a => hp.1 (.inr a.val)
  have hb : ∀ a,0 ≤ b a := fun a => hp.1 (.inr a.val)
  have hsum : (∑ a,d a)+(∑ a,b a) = ∑ a : Data,x a := by
    calc
      _ = ∑ a : Declared E G ⊕ Ambiguous E G,Sum.elim d b a := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := Fintype.sum_equiv (equiv E G) _ _ (by intro a;cases a <;> rfl)
  have hmass : rootMass z+(typeMass ((typePartition (kind E G)).mass d)+(∑ a,b a)) = 1 := by
    rw [typeMass_mass,hsum]
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rootMass] using hp.2
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G).mp hG
  have hlegal : ∀ a,(GuardedRootCode.candidates E G a).Nonempty := by
    intro a
    simpa only [RootedDataRestriction.outer_eq G houter] using hm.code_legal a
  have hcausal := StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G hG
  have hlocal := StructuralCausalRules.local_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock G hcausal
  have ho : RootShadow.IsOuter H := RootedDataEmbedding.isOuter G _ houter
  have hf := RootedDataEmbedding.free _ G (equiv E G).toEmbedding hlocal
  have hc : DecodedMatchingExtraction.Covered (outer H) Finset.univ := by
    rw [RootedDataRestriction.outer_eq H ho]
    apply RootedDataEmbedding.covered G _ Finset.univ
    · simpa only [RootedDataRestriction.outer_eq G houter] using hcover
    · exact fun _ => Finset.mem_univ _
  have hdecl : ∀ a,GuardedRootCode.candidates E (outer H) (Sum.inl a) = {kind E G a} := by
    intro a
    rw [RootedDataRestriction.candidates_outer,split_candidates]
    exact candidates_declared E G a
  have hamb : ∀ a,2 ≤ (GuardedRootCode.candidates E H (Sum.inr a)).card := by
    intro a
    rw [split_candidates]
    exact candidates_ambiguous E G hlegal a
  have hret := StructuralAmbiguityDeletion.retained_score_le_phi
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β)) p.scalar p.modules
    H ho hf hc (kind E G) hdecl z d hz hd
  have hcap := ActualDecoratedAmbiguityDeletion.score_le_cappedScore p.scalar H (kind E G)
    ho hamb z d b κ ConcreteInnerGap.uniformUpper OrdinaryConcreteDeclaredReduction.epsilon act
    p.thresholds.ambiguity.roots_pos hz hd hb ConcreteInnerGap.uniformUpper_bounds.1.le
    OrdinaryConcreteDeclaredReduction.uniformUpper_le (hκ.trans (innerCoefficient_le β)) hret
  rw [split_score] at hcap
  have hmargin := p.scalar.pointwise_strict_margins_near_maximum z
    ((typePartition (kind E G)).mass d) (∑ a,b a) 0 OrdinaryConcreteDeclaredReduction.epsilon
    (coarseScore G κ active z x) (2*p.moduleHalf) p.thresholds.ambiguity.kinds_pos hz
    (StructuralThree.mass_nonneg (kind E G) d hd) (Finset.sum_nonneg fun a _ => hb a)
    (by norm_num) hmass p.thresholds.ambiguity.epsilon_pos p.thresholds.ambiguity.epsilon_mass
    p.thresholds.ambiguity.module_bound p.thresholds.ambiguity.reference_size
    p.thresholds.ambiguity.localization_size p.thresholds.ambiguity.quartic_size
    hcap hnear p.thresholds.root_size p.thresholds.type_size
  refine ⟨fun r => (hmargin.1 r).1,fun A => ?_⟩
  simpa only [d,ActualCandidateNormalization.declared_mass] using (hmargin.2 A).1

theorem result_margins_of_near (R : ReductionResult p β (Data := Data))
    (hnear : p.scalar.macroMaximum-threshold p ≤ R.score) :
    (∀ r,15/(16*(Fintype.card p.Roots : ℝ)) < R.terminal.weights (.inl r)) ∧
    (∀ A : p.PhysicalKinds,7/(16*(Fintype.card p.Roots : ℝ)) <
      ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph (fun C => C = {A})
        (fun a => R.terminal.weights (.inr a))) := by
  obtain ⟨active,hscore,_⟩ := OrdinaryDeclaredReduction.exists_supported_active R
  have hm := covered_margins_of_near p β (OrdinaryDecoratedSupport.graph R)
    (OrdinaryDecoratedSupport.isOuter R)
    (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
    (OrdinaryDecoratedSupport.covered R) (OrdinaryDecoratedSupport.rootWeight R)
    (OrdinaryDecoratedSupport.dataWeight R) R.coefficient active
    (OrdinaryDecoratedSupport.probability R) R.coefficient_le_density (by rwa [← hscore])
  refine ⟨hm.1,fun A => ?_⟩
  have h := hm.2 A
  rwa [ActualCandidateMass.support] at h

end TuranUniversality.StructuralThree.ClockedMacroResultMargins
