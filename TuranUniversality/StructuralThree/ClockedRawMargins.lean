module

public import TuranUniversality.StructuralThree.ClockedResultMargins
public import TuranUniversality.StructuralThree.ClockedRawAmbiguity

/-!
# Positive original root weights and actual singleton candidate masses

The original graph need not be covered or declared.  A genuine finite law
preserves every root at every outcome and preserves every fixed candidate
class in expectation.  High-scoring outcomes have the proved actual
retained margins.  The deficit bounds the probability of the other
outcomes, yielding uniform margins at the unchanged original weights.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedRawMargins

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def tolerance (p : Parameters) (F : ℝ) : ℝ :=
  ClockedResultMargins.threshold p F / 2

theorem tolerance_pos (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < tolerance p F := by
  have h := ClockedResultMargins.threshold_pos p F hF
  unfold tolerance
  linarith

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)

include hF hbound hH hx in
theorem leaf_margins (C : ClockedRawLaw.Law p H x) :
    C.law.All (fun s =>
      F - ClockedResultMargins.threshold p F ≤
        ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
          (ClockedRawLaw.actualCoefficient p H x) s →
      (∀ r, 15 / (32 * (Fintype.card p.Roots : ℝ)) < s.2 (.inl r)) ∧
      (∀ A : p.PhysicalKinds, 7 / (32 * (Fintype.card p.Roots : ℝ)) <
        ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
          (fun a => s.2 (.inr a)))) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro s hs hnear
  have hm := ClockedResultMargins.margins_of_near p β F hF hbound
    (ClockedRawLaw.resultOfLeaf p H x C β hH hx s hs)
    (by simpa only [ClockedRawLaw.result_score] using hnear)
  refine ⟨hm.1, fun A => ?_⟩
  have ha := hm.2 A
  change 7 / (32 * (Fintype.card p.Roots : ℝ)) <
    ActualCandidateMass.mass (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H)
      (fun C => C = {A}) (fun a => s.2 (.inr a)) at ha
  rwa [ClockedRawAmbiguity.normalized_candidate_mass] at ha

include hF hbound hH hx in
/-- A quantitative category bound in the original host, derived by
averaging actual high-scoring terminal outcomes. -/
theorem category_lower_of_gain
    (hgain : p.scalar.macroMaximum < H.edgePolynomial x) (A : p.PhysicalKinds) :
    (7 / (32 * (Fintype.card p.Roots : ℝ))) *
        (1 - (F - H.edgePolynomial x) / ClockedResultMargins.threshold p F) ≤
      ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
        (fun a => x (.inr a)) := by
  obtain ⟨C, hscore⟩ := ClockedRawPositiveInner.exists_law_of_gain p β H hH x hx hgain
  let P := ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
    (ClockedRawLaw.actualCoefficient p H x)
  let Y := fun s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ) =>
    ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
      (fun a => s.2 (.inr a))
  have hY : C.law.All (fun s => 0 ≤ Y s ∧ Y s ≤ 1) := C.probability.imp fun s hs =>
    ⟨ActualCandidateMass.mass_nonneg _ _ _ _ (fun a => hs.1 (.inr a)),
      ActualCandidateMass.mass_le_one _ _ _ _ hs⟩
  have hleaf := leaf_margins p β F hF hbound H hH x hx C
  have hnear : C.law.All (fun s => F - ClockedResultMargins.threshold p F ≤ P s →
      7 / (32 * (Fintype.card p.Roots : ℝ)) ≤ Y s ∧ Y s ≤ 1) := by
    apply (hleaf.and hY).imp
    intro s hs hnear
    exact ⟨((hs.1 hnear).2 A).le, hs.2.2⟩
  have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have h := (C.law.category_expect_bounds_of_deficit P Y (H.edgePolynomial x) F F
    (ClockedResultMargins.threshold p F) (7 / (32 * (Fintype.card p.Roots : ℝ))) 1
    (ClockedResultMargins.threshold_pos p F hF) le_rfl
    (ClockedRawLaw.all_score_le p H x C β hH hx F hF.le hbound)
    hscore (by positivity) (by norm_num) hY hnear).1
  change _ ≤ C.law.expect Y at h
  simpa only [Y, ClockedRawAmbiguity.mean_candidate_mass] using h

include hF hbound hH hx in
/-- Every root and every actual singleton candidate type has uniformly
positive mass at the original probability weighting near the true maximum. -/
theorem margins_of_near
    (hnear : F - tolerance p F ≤ H.edgePolynomial x) :
    (∀ r, 15 / (32 * (Fintype.card p.Roots : ℝ)) < x (.inl r)) ∧
    (∀ A : p.PhysicalKinds, 7 / (64 * (Fintype.card p.Roots : ℝ)) ≤
      ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun C => C = {A})
        (fun a => x (.inr a))) := by
  have hη := ClockedResultMargins.threshold_pos p F hF
  have ht : F - ClockedResultMargins.threshold p F ≤ F - tolerance p F := by
    unfold tolerance
    linarith
  have hgain := (ClockedResultMargins.above_macro p F hF).trans_le (ht.trans hnear)
  constructor
  · obtain ⟨C, hscore⟩ := ClockedRawPositiveInner.exists_law_of_gain p β H hH x hx hgain
    obtain ⟨s, hs, hmax⟩ := C.law.exists_leaf_ge_expect
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
        (ClockedRawLaw.actualCoefficient p H x))
    have hm := (leaf_margins p β F hF hbound H hH x hx C).of_leaf hs
      (ht.trans (hnear.trans (hscore.trans hmax)))
    intro r
    have hr := hm.1 r
    rwa [(C.outside.of_leaf hs) (.inl r) (RootedRandomReduction.inl_not_mem_dataVertices r)] at hr
  · intro A
    have hcat := category_lower_of_gain p β F hF hbound H hH x hx hgain A
    have hg : (F - H.edgePolynomial x) / ClockedResultMargins.threshold p F ≤ 1 / 2 := by
      apply (div_le_iff₀ hη).mpr
      change F - ClockedResultMargins.threshold p F / 2 ≤ H.edgePolynomial x at hnear
      linarith
    have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
    have hpos : 0 ≤ 7 / (32 * (Fintype.card p.Roots : ℝ)) := by positivity
    calc
      7 / (64 * (Fintype.card p.Roots : ℝ)) =
          (7 / (32 * (Fintype.card p.Roots : ℝ))) / 2 := by ring
      _ ≤ (7 / (32 * (Fintype.card p.Roots : ℝ))) *
          (1 - (F - H.edgePolynomial x) / ClockedResultMargins.threshold p F) := by nlinarith
      _ ≤ _ := hcat

end TuranUniversality.StructuralThree.ClockedRawMargins
