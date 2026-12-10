module

public import TuranUniversality.StructuralThree.ClockedMacroResultMargins
public import TuranUniversality.StructuralThree.ClockedUnmarkedLaw
public import TuranUniversality.StructuralThree.ClockedRawAmbiguity

@[expose] public section

/-! # Original root and type margins including the macro boundary

The positive-inner and zero-inner finite reduction laws cover every
original probability weighting. Both retain the roots pointwise and
the fixed original candidate classes in expectation. The actual terminal
macro margins therefore yield uniform original margins near any sharp
bound at least the macro value, including equality with that value.
-/

namespace TuranUniversality.StructuralThree.ClockedUnifiedRawMargins

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

noncomputable def tolerance (p : Parameters) : ℝ := ClockedMacroResultMargins.threshold p/2

theorem tolerance_pos (p : Parameters) : 0 < tolerance p := by
  have h := ClockedMacroResultMargins.threshold_pos p
  unfold tolerance
  linarith

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

theorem margins_of_law {Outcome : Type v} (F : ℝ) (μ : FiniteLaw Outcome)
    (P : Outcome → ℝ) (y : Outcome → p.Roots ⊕ Data → ℝ)
    (hprob : μ.All (fun a => ProbabilityWeights (y a)))
    (hfixed : μ.All (fun a => ∀ r,y a (.inl r) = x (.inl r)))
    (hmean : ∀ A : p.PhysicalKinds,
      μ.expect (fun a => ActualCandidateMass.mass (codePairs p.scalar.codes) H
        (fun C => C = {A}) (fun d => y a (.inr d))) =
      ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
        (fun d => x (.inr d)))
    (hupper : μ.All (fun a => P a ≤ F)) (hscore : H.edgePolynomial x ≤ μ.expect P)
    (hleaf : μ.All (fun a => F-ClockedMacroResultMargins.threshold p ≤ P a →
      (∀ r,15/(16*(Fintype.card p.Roots : ℝ)) < y a (.inl r)) ∧
      (∀ A : p.PhysicalKinds,7/(16*(Fintype.card p.Roots : ℝ)) <
        ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
          (fun d => y a (.inr d)))))
    (hnear : F-tolerance p ≤ H.edgePolynomial x) :
    (∀ r,15/(16*(Fintype.card p.Roots : ℝ)) < x (.inl r)) ∧
    (∀ A : p.PhysicalKinds,7/(32*(Fintype.card p.Roots : ℝ)) ≤
      ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
        (fun d => x (.inr d))) := by
  have hη := ClockedMacroResultMargins.threshold_pos p
  have ht : F-ClockedMacroResultMargins.threshold p ≤ F-tolerance p := by
    unfold tolerance
    linarith
  have hq : (0:ℝ) < Fintype.card p.Roots := by
    exact_mod_cast p.thresholds.ambiguity.roots_pos
  constructor
  · obtain ⟨a,ha,hmax⟩ := μ.exists_leaf_ge_expect P
    have hm := (hleaf.of_leaf ha) (ht.trans (hnear.trans (hscore.trans hmax)))
    intro r
    simpa only [(hfixed.of_leaf ha) r] using hm.1 r
  · intro A
    let Y := fun a => ActualCandidateMass.mass (codePairs p.scalar.codes) H
      (fun C => C = {A}) (fun d => y a (.inr d))
    have hY : μ.All (fun a => 0 ≤ Y a ∧ Y a ≤ 1) := hprob.imp fun a ha =>
      ⟨ActualCandidateMass.mass_nonneg _ _ _ _ (fun d => ha.1 (.inr d)),
        ActualCandidateMass.mass_le_one _ _ _ _ ha⟩
    have hgood : μ.All (fun a => F-ClockedMacroResultMargins.threshold p ≤ P a →
        7/(16*(Fintype.card p.Roots : ℝ)) ≤ Y a ∧ Y a ≤ 1) := by
      apply (hleaf.and hY).imp
      intro a ha hpa
      exact ⟨((ha.1 hpa).2 A).le,ha.2.2⟩
    have h := (μ.category_expect_bounds_of_deficit P Y (H.edgePolynomial x) F F
      (ClockedMacroResultMargins.threshold p) (7/(16*(Fintype.card p.Roots : ℝ))) 1
      hη le_rfl hupper hscore (by positivity) (by norm_num) hY hgood).1
    change _ ≤ μ.expect Y at h
    rw [show μ.expect Y = ActualCandidateMass.mass (codePairs p.scalar.codes) H
      (fun C => C = {A}) (fun d => x (.inr d)) from hmean A] at h
    have hg : (F-H.edgePolynomial x)/ClockedMacroResultMargins.threshold p ≤ 1/2 := by
      apply (div_le_iff₀ hη).mpr
      change F-ClockedMacroResultMargins.threshold p/2 ≤ H.edgePolynomial x at hnear
      linarith
    have hpos : 0 ≤ 7/(16*(Fintype.card p.Roots : ℝ)) := by positivity
    calc
      7/(32*(Fintype.card p.Roots : ℝ)) = (7/(16*(Fintype.card p.Roots : ℝ)))/2 := by ring
      _ ≤ (7/(16*(Fintype.card p.Roots : ℝ)))*
          (1-(F-H.edgePolynomial x)/ClockedMacroResultMargins.threshold p) := by nlinarith
      _ ≤ _ := h

/-- Uniform margins in the unchanged original host, including zero inner
mass and the exact macro-value boundary. -/
theorem margins_of_near (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H) (hx : ProbabilityWeights x)
    (hnear : F-tolerance p ≤ H.edgePolynomial x) :
    (∀ r,15/(16*(Fintype.card p.Roots : ℝ)) < x (.inl r)) ∧
    (∀ A : p.PhysicalKinds,7/(32*(Fintype.card p.Roots : ℝ)) ≤
      ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
        (fun d => x (.inr d))) := by
  by_cases hzero : innerMass ((endpointData H).image Sum.inr) x = 0
  · obtain ⟨c,C,hscore⟩ := ClockedUnmarkedLaw.exists_law p H x β hH hx hzero
    apply margins_of_law p H x F C.law (ClockedRawLaw.outerGraph p H).edgePolynomial id
      C.probability (C.outside.imp fun y hy r => hy (.inl r)
        (RootedRandomReduction.inl_not_mem_dataVertices r))
      (fun A => ClockedUnmarkedLaw.mean_candidate_mass p H x c C (fun C => C = {A}))
      (ClockedUnmarkedLaw.all_score_le p H x c C β hH hx hzero F hmacro hbound) hscore ?_ hnear
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro y hy hs
    have hm := ClockedMacroResultMargins.result_margins_of_near p β
      (ClockedUnmarkedLaw.resultOfLeaf p H x c C β hH hx hzero y hy) (by
        rw [ClockedUnmarkedLaw.result_score]
        exact (sub_le_sub_right hmacro _).trans hs)
    refine ⟨hm.1,fun A => ?_⟩
    have ha := hm.2 A
    change 7/(16*(Fintype.card p.Roots : ℝ)) < ActualCandidateMass.mass
      (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H) (fun C => C = {A})
        (fun d => y (.inr d)) at ha
    rwa [ClockedRawAmbiguity.normalized_candidate_mass] at ha
  · have ha : 0 < innerMass ((endpointData H).image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm hzero)
    obtain ⟨C,hscore⟩ := ClockedRawLaw.exists_law p H x β hH hx ha
    apply margins_of_law p H x F C.law
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
        (ClockedRawLaw.actualCoefficient p H x)) Prod.snd
      C.probability (C.outside.imp fun y hy r => hy (.inl r)
        (RootedRandomReduction.inl_not_mem_dataVertices r))
      (fun A => ClockedRawAmbiguity.mean_candidate_mass p H x C (fun C => C = {A}))
      (ClockedRawLaw.all_score_le p H x C β hH hx F hmacro hbound) hscore ?_ hnear
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro s hs hnear
    have hm := ClockedMacroResultMargins.result_margins_of_near p β
      (ClockedRawLaw.resultOfLeaf p H x C β hH hx s hs) (by
        rw [ClockedRawLaw.result_score]
        exact (sub_le_sub_right hmacro _).trans hnear)
    refine ⟨hm.1,fun A => ?_⟩
    have h := hm.2 A
    change 7/(16*(Fintype.card p.Roots : ℝ)) < ActualCandidateMass.mass
      (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H) (fun C => C = {A})
        (fun d => s.2 (.inr d)) at h
    rwa [ClockedRawAmbiguity.normalized_candidate_mass] at h

end TuranUniversality.StructuralThree.ClockedUnifiedRawMargins
