module

public import TuranUniversality.StructuralThree.ClockedGlobalUpper
public import TuranUniversality.StructuralThree.ActualDeclaredGap
public import TuranUniversality.StructuralThree.AmbiguousMaximum

/-!
# A uniform actual ambiguity deficit on every covered terminal support

Above the macro value the genuine declaration deletion improves the
score by a linear ambiguity penalty.  Below the macro value the fixed
positive separation from the completed maximum pays for the entire
ambiguous mass.  Thus the estimate holds at every terminal outcome.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedCoveredAmbiguity

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit ActualCandidatePartition ActualDeclaredNormalization
  AmbiguityDeletion

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

noncomputable def penalty (p : Parameters) (F : ℝ) : ℝ :=
  min p.scalar.ambiguityGap (F - p.scalar.macroMaximum)

theorem penalty_pos (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < penalty p F :=
  lt_min (p.scalar.ambiguityGap_pos OrdinaryConcreteDeclaredReduction.epsilon
    (2 * p.moduleHalf) p.thresholds.ambiguity) (sub_pos.mpr hF)

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem mass_le_one (G : RGraph (p.Roots ⊕ Data) 3) (z : p.Roots → ℝ) (x : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z x)) :
    ambiguousMass (codePairs p.scalar.codes) G x ≤ 1 := by
  let E := codePairs p.scalar.codes
  have hsplit : (∑ a : Declared E G, x a.val) + (∑ b : Ambiguous E G, x b.val) = ∑ a, x a := by
    calc
      _ = ∑ a : Declared E G ⊕ Ambiguous E G, x (equiv E G a) := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := Fintype.sum_equiv (equiv E G) _ _ (by intro a; rfl)
  have hm : (∑ r, z r) + (∑ a, x a) = 1 := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hp.2
  have hz : 0 ≤ ∑ r, z r := Finset.sum_nonneg fun r _ => hp.1 (.inl r)
  have hd : 0 ≤ ∑ a : Declared E G, x a.val := Finset.sum_nonneg fun a _ => hp.1 (.inr a.val)
  change (∑ b : Ambiguous E G, x b.val) ≤ 1
  linarith

include hF hbound in
theorem deficit (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
    (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
    (hactive : ∀ a, active = some a → GuardedRootCode.CodeCompatible
      (codePairs p.scalar.codes) G a (payload (StructuralClockedMachine.terminal p.padding))) :
    penalty p F * ambiguousMass (codePairs p.scalar.codes) G x ≤ F - coarseScore G κ active z x := by
  let E := codePairs p.scalar.codes
  have hw : 0 ≤ ambiguousMass E G x := Finset.sum_nonneg fun a _ => hp.1 (.inr a.val)
  by_cases hgain : p.scalar.macroMaximum < coarseScore G κ active z x
  · have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock (StructuralClockedMachine.rules p.padding β) G).mp hG
    have hlegal : ∀ a, (GuardedRootCode.candidates E G a).Nonempty := by
      intro a
      simpa only [RootedDataRestriction.outer_eq G houter] using hm.code_legal a
    have hcausal := StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock (StructuralClockedMachine.rules p.padding β) G hG
    have hlocal := StructuralCausalRules.local_avoidance (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (decodeGraph (forbiddenCompiler β)) E p.scalar.rootBlock G hcausal
    obtain ⟨a, ha, hprob, hgap⟩ := gap_of_positive_gain
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β)) p.scalar p.modules
      G houter hlocal hcover hlegal OrdinaryConcreteDeclaredReduction.epsilon
      (2 * p.moduleHalf) p.thresholds.ambiguity z x κ ConcreteInnerGap.uniformUpper active hp
      ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
      (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) hgain
    have hmem : payload (StructuralClockedMachine.terminal p.padding) ∈ GuardedRootCode.candidates E G a.val := by
      simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and] using hactive a.val ha
    have hk : kind E G a = payload (StructuralClockedMachine.terminal p.padding) := by
      rw [candidates_declared E G a] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    have hpay : GuardedRootCode.candidates E (outer (declaredGraph E G)) a =
        {payload (StructuralClockedMachine.terminal p.padding)} := by
      rw [declared_candidates, hk]
    have hu := hbound _ (declaredGraph E G) (declared_isOuter E G houter)
      (declared_free E G (p.rootedFamily β) hG) (declared_covered E G houter hcover)
      (kind E G) (declared_candidates E G)
      (normalize z (ambiguousMass E G x))
      (normalize (fun d : Declared E G => x d.val) (ambiguousMass E G x)) a hprob hpay κ hκ
    have hd := mul_le_mul_of_nonneg_right (min_le_left p.scalar.ambiguityGap (F - p.scalar.macroMaximum)) hw
    exact hd.trans (hgap.trans (sub_le_sub_right hu _))
  · have hmass := mass_le_one p G z x hp
    have hd : penalty p F * ambiguousMass E G x ≤ penalty p F := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass (penalty_pos p F hF).le
    have hpen : penalty p F ≤ F - p.scalar.macroMaximum := min_le_right _ _
    have hs := le_of_not_gt hgain
    linarith

end TuranUniversality.StructuralThree.ClockedCoveredAmbiguity
