module

public import TuranUniversality.StructuralThree.ClockedResultAmbiguity
public import TuranUniversality.StructuralThree.ClockedRawPositiveInner

/-!
# Original-weight ambiguity vanishes with the actual score deficit

Every terminal outcome has a proved linear ambiguity penalty.  The
candidate class is fixed throughout the finite law and its coordinate sum
has exactly the original expectation.  Thus the bound applies to the
original graph and original weights, before selecting or modifying any
terminal outcome.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedRawAmbiguity

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes ActualDeclaredNormalization

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

theorem normalized_candidate_mass (Q : Finset p.PhysicalKinds → Prop) [DecidablePred Q] :
    ActualCandidateMass.mass (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H) Q
        (fun a => x (.inr a)) =
      ActualCandidateMass.mass (codePairs p.scalar.codes) H Q (fun a => x (.inr a)) := by
  rw [ClockedRawLaw.outerGraph, ActualCandidateMass.normalize, ActualCandidateMass.outer]

theorem mean_candidate_mass (C : ClockedRawLaw.Law p H x)
    (Q : Finset p.PhysicalKinds → Prop) [DecidablePred Q] :
    C.law.expect (fun s => ActualCandidateMass.mass (codePairs p.scalar.codes) H Q
      (fun a => s.2 (.inr a))) =
      ActualCandidateMass.mass (codePairs p.scalar.codes) H Q (fun a => x (.inr a)) := by
  have h := C.mean_category (ActualCandidateMass.vertexClass (codePairs p.scalar.codes) H Q)
  simpa only [ActualCandidateMass.vertex_sum] using h

include hF hbound in
theorem terminal_deficit (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hx : ProbabilityWeights x) (C : ClockedRawLaw.Law p H x) :
    C.law.All (fun s => ClockedCoveredAmbiguity.penalty p F *
        ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun A => A.card ≠ 1)
          (fun a => s.2 (.inr a)) ≤
      F - ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
        (ClockedRawLaw.actualCoefficient p H x) s) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro s hs
  have hr := ClockedResultAmbiguity.deficit p β F hF hbound
    (ClockedRawLaw.resultOfLeaf p H x C β hH hx s hs)
  rw [ClockedRawLaw.result_score] at hr
  change ClockedCoveredAmbiguity.penalty p F *
      ambiguousMass (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H)
        (fun a => s.2 (.inr a)) ≤ _ at hr
  rw [ActualCandidateMass.ambiguous_eq, normalized_candidate_mass] at hr
  exact hr

include hF hbound in
/-- The linear loss holds in every actual rooted host at its original
probability weighting; coverage and declaration are proved inside the law. -/
theorem deficit (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hx : ProbabilityWeights x) :
    ClockedCoveredAmbiguity.penalty p F *
        ambiguousMass (codePairs p.scalar.codes) H (fun a => x (.inr a)) ≤
      F - H.edgePolynomial x := by
  rw [ActualCandidateMass.ambiguous_eq]
  by_cases hgain : p.scalar.macroMaximum < H.edgePolynomial x
  · obtain ⟨C, hscore⟩ := ClockedRawPositiveInner.exists_law_of_gain p β H hH x hx hgain
    exact C.law.linear_deficit
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
        (ClockedRawLaw.actualCoefficient p H x))
      (fun s => ActualCandidateMass.mass (codePairs p.scalar.codes) H (fun A => A.card ≠ 1)
        (fun a => s.2 (.inr a))) (H.edgePolynomial x) F (ClockedCoveredAmbiguity.penalty p F)
      _ hscore (mean_candidate_mass p H x C _) (terminal_deficit p β F hF hbound H x hH hx C)
  · have hm := ActualCandidateMass.mass_le_one (codePairs p.scalar.codes) H
      (fun A => A.card ≠ 1) x hx
    have hp := ClockedCoveredAmbiguity.penalty_pos p F hF
    have hb := mul_le_mul_of_nonneg_left hm hp.le
    have hpen : ClockedCoveredAmbiguity.penalty p F ≤ F - p.scalar.macroMaximum := min_le_right _ _
    have hs := le_of_not_gt hgain
    simp only [mul_one] at hb
    exact hb.trans (hpen.trans (sub_le_sub_left hs F))

include hF hbound in
theorem mass_le_deficit (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hx : ProbabilityWeights x) :
    ambiguousMass (codePairs p.scalar.codes) H (fun a => x (.inr a)) ≤
      (F - H.edgePolynomial x) / ClockedCoveredAmbiguity.penalty p F := by
  apply (le_div_iff₀ (ClockedCoveredAmbiguity.penalty_pos p F hF)).mpr
  rw [mul_comm]
  exact deficit p β F hF hbound H x hH hx

end TuranUniversality.StructuralThree.ClockedRawAmbiguity
