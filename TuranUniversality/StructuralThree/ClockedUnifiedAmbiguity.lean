module

public import TuranUniversality.StructuralThree.ActualDeclaredNear
public import TuranUniversality.StructuralThree.ClockedUnifiedRawMargins

@[expose] public section

/-! # Actual ambiguity deficit at and above the macro optimum

Near the macro strip, actual declaration normalization gives a fixed
linear gain even when no active decoration remains. Away from the strip,
the score deficit pays for the whole ambiguity mass. Averaging the two
genuine original-coordinate laws gives the bound in every rooted host,
including the zero-inner-mass and nonhalting cases.
-/

namespace TuranUniversality.StructuralThree.ClockedUnifiedAmbiguity

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  Weighted StructuralPhysicalTypes RootedGraphSplit ActualCandidatePartition
  ActualDeclaredNormalization AmbiguityDeletion ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

noncomputable def penalty (p : Parameters) : ℝ :=
  min p.scalar.ambiguityGap (ClockedMacroResultMargins.threshold p)

theorem penalty_pos (p : Parameters) : 0 < penalty p :=
  lt_min (p.scalar.ambiguityGap_pos OrdinaryConcreteDeclaredReduction.epsilon
    (2*p.moduleHalf) p.thresholds.ambiguity) (ClockedMacroResultMargins.threshold_pos p)

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

include hmacro hbound in
theorem covered_near_deletion
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
    (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
    (hactive : ∀ a,active = some a → GuardedRootCode.CodeCompatible
      (codePairs p.scalar.codes) G a (payload (StructuralClockedMachine.terminal p.padding)))
    (hnear : p.scalar.macroMaximum-ClockedMacroResultMargins.threshold p ≤ coarseScore G κ active z x) :
    let E := codePairs p.scalar.codes
    let w := ambiguousMass E G x
    let z' := normalize z w
    let x' := normalize (fun a : Declared E G => x a.val) w
    w < 1 ∧ ProbabilityWeights (Sum.elim z' x') ∧
      p.scalar.ambiguityGap*w ≤ coarseScore (declaredGraph E G) κ (retainedActive E G active) z' x' -
        coarseScore G κ active z x ∧
      coarseScore G κ active z x ≤ coarseScore (declaredGraph E G) κ (retainedActive E G active) z' x' ∧
      coarseScore (declaredGraph E G) κ (retainedActive E G active) z' x' ≤ F := by
  let E := codePairs p.scalar.codes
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
  obtain ⟨hw,hprob,hgap,hmono⟩ := normalize_of_near
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β)) p.scalar p.modules
    G houter hlocal hcover hlegal OrdinaryConcreteDeclaredReduction.epsilon (2*p.moduleHalf)
    p.thresholds.ambiguity z x κ ConcreteInnerGap.uniformUpper active hp
    ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (hκ.trans (innerCoefficient_le β)) hnear
  refine ⟨hw,hprob,hgap,hmono,?_⟩
  let w := ambiguousMass E G x
  let z' := normalize z w
  let x' := normalize (fun a : Declared E G => x a.val) w
  cases ha : retainedActive E G active with
  | none =>
    have hu := ClockedGlobalUpper.rooted_score_le p β F hmacro hbound (declaredGraph E G)
      (declared_free E G (p.rootedFamily β) hG) (Sum.elim z' x') hprob
    simpa only [coarseScore,ha,add_zero] using hu
  | some a =>
    have hsource := retainedActive_some E G active a ha
    have hmem : payload (StructuralClockedMachine.terminal p.padding) ∈
        GuardedRootCode.candidates E G a.val := by
      simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and]
        using hactive a.val hsource
    rw [candidates_declared E G a] at hmem
    have hk : kind E G a = payload (StructuralClockedMachine.terminal p.padding) :=
      (Finset.mem_singleton.mp hmem).symm
    have hpay : GuardedRootCode.candidates E (outer (declaredGraph E G)) a =
        {payload (StructuralClockedMachine.terminal p.padding)} := by rw [declared_candidates,hk]
    have hu := hbound _ (declaredGraph E G) (declared_isOuter E G houter)
      (declared_free E G (p.rootedFamily β) hG) (declared_covered E G houter hcover)
      (kind E G) (declared_candidates E G) z' x' a hprob hpay κ hκ
    simpa only [coarseScore,ha,StructuralDecoratedCylinder.score] using hu

include hmacro hbound in
theorem covered_deficit
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
    (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
    (hactive : ∀ a,active = some a → GuardedRootCode.CodeCompatible
      (codePairs p.scalar.codes) G a (payload (StructuralClockedMachine.terminal p.padding))) :
    penalty p*ambiguousMass (codePairs p.scalar.codes) G x ≤ F-coarseScore G κ active z x := by
  have hw : 0 ≤ ambiguousMass (codePairs p.scalar.codes) G x :=
    Finset.sum_nonneg fun a _ => hp.1 (.inr a.val)
  by_cases hnear : F-ClockedMacroResultMargins.threshold p ≤ coarseScore G κ active z x
  · have hd := covered_near_deletion p β F hmacro hbound G houter hG hcover z x κ active hp hκ hactive
      ((sub_le_sub_right hmacro _).trans hnear)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hw).trans
      (hd.2.2.1.trans (sub_le_sub_right hd.2.2.2.2 _))
  · have hm := ClockedCoveredAmbiguity.mass_le_one p G z x hp
    have hh := mul_le_mul_of_nonneg_left hm (penalty_pos p).le
    have hpen : penalty p ≤ ClockedMacroResultMargins.threshold p := min_le_right _ _
    have hs := le_of_not_ge hnear
    simp only [mul_one] at hh
    linarith

include hmacro hbound in
theorem result_deficit (R : ReductionResult p β (Data := Data)) :
    penalty p*ambiguousMass (codePairs p.scalar.codes) R.outerGraph
      (fun a => R.terminal.weights (.inr a)) ≤ F-R.score := by
  let E := codePairs p.scalar.codes
  obtain ⟨active,hscore,hsource⟩ := OrdinaryDeclaredReduction.exists_supported_active R
  have hactive : ∀ a,active = some a → GuardedRootCode.CodeCompatible E
      (OrdinaryDecoratedSupport.graph R) a (payload (StructuralClockedMachine.terminal p.padding)) := by
    intro a ha
    have hm : payload (StructuralClockedMachine.terminal p.padding) ∈
        GuardedRootCode.candidates E R.outerGraph a.val := by
      simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and]
        using R.active_payload_compatible a.val (hsource a ha)
    rw [← OrdinaryDecoratedSupport.candidates R a,RootedDataRestriction.candidates_outer] at hm
    simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and] using hm
  have h := covered_deficit p β F hmacro hbound (OrdinaryDecoratedSupport.graph R)
    (OrdinaryDecoratedSupport.isOuter R)
    (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
    (OrdinaryDecoratedSupport.covered R) (OrdinaryDecoratedSupport.rootWeight R)
    (OrdinaryDecoratedSupport.dataWeight R) R.coefficient active
    (OrdinaryDecoratedSupport.probability R) R.coefficient_le_density hactive
  rwa [← hscore,ActualCandidateMass.support_ambiguous] at h

include hmacro hbound in
/-- A fixed positive ambiguity penalty in the original arbitrary rooted
graph, including equality of the sharp value with the macro baseline. -/
theorem raw_deficit (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    penalty p*ambiguousMass (codePairs p.scalar.codes) H (fun a => x (.inr a)) ≤
      F-H.edgePolynomial x := by
  rw [ActualCandidateMass.ambiguous_eq]
  by_cases hzero : innerMass ((endpointData H).image Sum.inr) x = 0
  · obtain ⟨c,C,hscore⟩ := ClockedUnmarkedLaw.exists_law p H x β hH hx hzero
    apply C.law.linear_deficit (ClockedRawLaw.outerGraph p H).edgePolynomial
      (fun y => ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun A => A.card ≠ 1)
        (fun a => y (.inr a))) (H.edgePolynomial x) F (penalty p) _ hscore
      (ClockedUnmarkedLaw.mean_candidate_mass p H x c C _) ?_
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro y hy
    have h := result_deficit p β F hmacro hbound
      (ClockedUnmarkedLaw.resultOfLeaf p H x c C β hH hx hzero y hy)
    rw [ClockedUnmarkedLaw.result_score] at h
    change penalty p*ambiguousMass (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H)
      (fun a => y (.inr a)) ≤ _ at h
    rwa [ActualCandidateMass.ambiguous_eq,ClockedRawAmbiguity.normalized_candidate_mass] at h
  · have ha : 0 < innerMass ((endpointData H).image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm hzero)
    obtain ⟨C,hscore⟩ := ClockedRawLaw.exists_law p H x β hH hx ha
    apply C.law.linear_deficit
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H) (ClockedRawLaw.actualCoefficient p H x))
      (fun s => ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun A => A.card ≠ 1)
        (fun a => s.2 (.inr a))) (H.edgePolynomial x) F (penalty p) _ hscore
      (ClockedRawAmbiguity.mean_candidate_mass p H x C _) ?_
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro s hs
    have h := result_deficit p β F hmacro hbound (ClockedRawLaw.resultOfLeaf p H x C β hH hx s hs)
    rw [ClockedRawLaw.result_score] at h
    change penalty p*ambiguousMass (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H)
      (fun a => s.2 (.inr a)) ≤ _ at h
    rwa [ActualCandidateMass.ambiguous_eq,ClockedRawAmbiguity.normalized_candidate_mass] at h

include hmacro hbound in
theorem mass_le_deficit (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ambiguousMass (codePairs p.scalar.codes) H (fun a => x (.inr a)) ≤
      (F-H.edgePolynomial x)/penalty p := by
  apply (le_div_iff₀ (penalty_pos p)).mpr
  rw [mul_comm]
  exact raw_deficit p β F hmacro hbound H hH x hx

end TuranUniversality.StructuralThree.ClockedUnifiedAmbiguity
