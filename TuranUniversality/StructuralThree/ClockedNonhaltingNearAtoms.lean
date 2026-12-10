module

public import TuranUniversality.StructuralThree.ClockedNonhaltingCoarseDefect
public import TuranUniversality.StructuralThree.ClockedUnifiedAmbiguity
public import TuranUniversality.StructuralThree.ClockedNonhaltingAtoms

@[expose] public section

/-! # Actual indexed atoms in near-optimal terminal outcomes

The original covered candidate partition may be ambiguous and the active
decoration may be absent. Actual declaration normalization, the nonhalting
physical-defect loss and the machine cutoff force every original indexed
coordinate to be small, with a threshold independent of the data carrier.
-/

namespace TuranUniversality.StructuralThree.ClockedNonhaltingNearAtoms

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  Weighted StructuralPhysicalTypes RootedGraphSplit ActualCandidatePartition
  ActualDeclaredNormalization AmbiguityDeletion ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 1000000

noncomputable def threshold (p : Parameters) (ε : ℝ) (W : ℕ) : ℝ :=
  min (ClockedMacroResultMargins.threshold p)
    ((ClockedDeclaredMargins.gamma p/4)*ClockedNonhaltingAtoms.threshold p ε W)

theorem threshold_pos (p : Parameters) (ε : ℝ) (hε : 0 < ε) (W : ℕ) :
    0 < threshold p ε W :=
  lt_min (ClockedMacroResultMargins.threshold_pos p)
    (mul_pos (div_pos (ClockedDeclaredMargins.gamma_pos p) (by norm_num))
      (ClockedNonhaltingAtoms.threshold_pos p ε hε W))

universe u
variable (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

include hβ in
theorem covered_indexed_lt
    (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
    (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
    (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
    (hactive : ∀ a,active = some a → GuardedRootCode.CodeCompatible
      (codePairs p.scalar.codes) G a (payload (StructuralClockedMachine.terminal p.padding)))
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ))
    (hnear : p.scalar.macroMaximum-threshold p ε W ≤ coarseScore G κ active z x)
    (a : Data) (k : p.PhysicalKinds)
    (ha : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {k})
    (hk : k ≠ neutral (StructuralClockedMachine.terminal p.padding)) : x a < ε := by
  let E := codePairs p.scalar.codes
  let w := ambiguousMass E G x
  let G' := declaredGraph E G
  let z' := normalize z w
  let x' := normalize (fun d : Declared E G => x d.val) w
  have hnear0 : p.scalar.macroMaximum-ClockedMacroResultMargins.threshold p ≤ coarseScore G κ active z x :=
    (sub_le_sub_left (min_le_left _ _) _).trans hnear
  obtain ⟨hw,hprob,hgap,hmono,_⟩ := ClockedUnifiedAmbiguity.covered_near_deletion p β
    p.scalar.macroMaximum le_rfl (ClockedNonhaltingBounds.decorated p β hβ)
    G houter hG hcover z x κ active hp hκ hactive hnear0
  have hG' : RootedGraphPatterns.Free (p.rootedFamily β) G' := declared_free E G _ hG
  have hc' : DecodedMatchingExtraction.Covered (outer G') Finset.univ := declared_covered E G houter hcover
  have hpay' : ∀ d,retainedActive E G active = some d →
      GuardedRootCode.candidates E (outer G') d = {payload (StructuralClockedMachine.terminal p.padding)} := by
    intro d hd
    have hsource := retainedActive_some E G active d hd
    have hm : payload (StructuralClockedMachine.terminal p.padding) ∈ GuardedRootCode.candidates E G d.val := by
      simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and] using hactive d.val hsource
    rw [candidates_declared E G d] at hm
    have hkind := (Finset.mem_singleton.mp hm).symm
    rw [declared_candidates,hkind]
  have hD := ClockedNonhaltingCoarseDefect.losses_le_deficit p β hβ G'
    (declared_isOuter E G houter) hG' hc' (kind E G) (declared_candidates E G)
    z' x' κ (retainedActive E G active) hprob hκ hpay' (hnear0.trans hmono)
  have hγ := ClockedDeclaredMargins.gamma_pos p
  have hδ := ClockedNonhaltingAtoms.threshold_pos p ε hε W
  have ht : threshold p ε W ≤ (ClockedDeclaredMargins.gamma p/4)*ClockedNonhaltingAtoms.threshold p ε W :=
    min_le_right _ _
  have hsmall : ClockedNonhaltingDefect.defect p β G' hG' hc' x' <
      ClockedNonhaltingAtoms.threshold p ε W := by
    have hscore : coarseScore G κ active z x ≤
        coarseScore G' κ (retainedActive E G active) z' x' := hmono
    nlinarith
  have hx' : ∀ d,0 ≤ x' d := fun d => hprob.1 (.inr d)
  have hmass : ∑ d,x' d ≤ 1 := by
    have hz : 0 ≤ ∑ r,z' r := Finset.sum_nonneg fun r _ => hprob.1 (.inl r)
    have hm : (∑ r,z' r)+(∑ d,x' d) = 1 := by
      simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hprob.2
    linarith
  have ha' : GuardedRootCode.candidates E G a = {k} := by
    simpa only [RootedDataRestriction.candidates_outer] using ha
  let d : Declared E G := ⟨a,by rw [ha',Finset.card_singleton]⟩
  have hkind : kind E G d = k := Finset.singleton_inj.mp ((candidates_declared E G d).symm.trans ha')
  have hd' : GuardedRootCode.candidates E (outer G') d = {k} := by rw [declared_candidates,hkind]
  have hxd := ClockedNonhaltingAtoms.indexed_lt p β hβ G' hG' hc' x' hx' hmass ε hε W hW hsmall d k hd' hk
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun b _ => hp.1 (.inr b.val)
  have hle : x a ≤ x' d := by
    change x a ≤ x a/(1-w)
    apply (le_div_iff₀ (sub_pos.mpr hw)).mpr
    have hx : 0 ≤ x a := hp.1 (.inr a)
    nlinarith [mul_nonneg hx hw0]
  exact hle.trans_lt hxd

include hβ in
theorem result_indexed_lt (R : ReductionResult p β (Data := Data))
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ))
    (hnear : p.scalar.macroMaximum-threshold p ε W ≤ R.score)
    (a : Data) (k : p.PhysicalKinds)
    (ha : GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a = {k})
    (hk : k ≠ neutral (StructuralClockedMachine.terminal p.padding)) : R.terminal.weights (.inr a) < ε := by
  classical
  by_cases hpos : 0 < R.terminal.weights (.inr a)
  · let d : OrdinaryDecoratedSupport.Carrier R := ⟨a,by
      exact (ProtectedReducedBridge.mem_dataSupport _ a).mpr hpos⟩
    obtain ⟨active,hscore,hsource⟩ := OrdinaryDeclaredReduction.exists_supported_active R
    have hactive : ∀ d,active = some d → GuardedRootCode.CodeCompatible (codePairs p.scalar.codes)
        (OrdinaryDecoratedSupport.graph R) d (payload (StructuralClockedMachine.terminal p.padding)) := by
      intro d hd
      have hm : payload (StructuralClockedMachine.terminal p.padding) ∈
          GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph d.val := by
        simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and]
          using R.active_payload_compatible d.val (hsource d hd)
      rw [← OrdinaryDecoratedSupport.candidates R d,RootedDataRestriction.candidates_outer] at hm
      simpa only [GuardedRootCode.candidates,Finset.mem_filter,Finset.mem_univ,true_and] using hm
    exact covered_indexed_lt p β hβ (OrdinaryDecoratedSupport.graph R)
      (OrdinaryDecoratedSupport.isOuter R)
      (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
        (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
        (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
      (OrdinaryDecoratedSupport.covered R) (OrdinaryDecoratedSupport.rootWeight R)
      (OrdinaryDecoratedSupport.dataWeight R) R.coefficient active (OrdinaryDecoratedSupport.probability R)
      R.coefficient_le_density hactive ε hε W hW (by rwa [← hscore]) d k
      (by rw [OrdinaryDecoratedSupport.candidates];exact ha) hk
  · exact lt_of_le_of_lt (le_of_not_gt hpos) hε

include hβ in
theorem result_indexed_square_le (R : ReductionResult p β (Data := Data))
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ))
    (hnear : p.scalar.macroMaximum-threshold p ε W ≤ R.score)
    (I : Finset Data) (hI : ∀ a ∈ I,∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph a = {k} ∧
        k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    ∑ a ∈ I,(R.terminal.weights (.inr a))^2 ≤ ε := by
  have hm : ∑ a ∈ I,R.terminal.weights (.inr a) ≤ 1 := by
    have hi : (∑ a ∈ I,R.terminal.weights (.inr a)) =
        ∑ v ∈ I.image Sum.inr,R.terminal.weights v := (Finset.sum_image (by simp)).symm
    rw [hi]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => R.terminal.probability.1 v)).trans_eq R.terminal.probability.2
  calc
    _ ≤ ∑ a ∈ I,ε*R.terminal.weights (.inr a) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨k,hk,hne⟩ := hI a ha
      have hs := result_indexed_lt p β hβ R ε hε W hW hnear a k hk hne
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (R.terminal.probability.1 (.inr a))]
    _ = ε*(∑ a ∈ I,R.terminal.weights (.inr a)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε*1 := mul_le_mul_of_nonneg_left hm hε.le
    _ = ε := mul_one _

end TuranUniversality.StructuralThree.ClockedNonhaltingNearAtoms
