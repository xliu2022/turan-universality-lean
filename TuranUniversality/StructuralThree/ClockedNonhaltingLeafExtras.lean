module

public import TuranUniversality.StructuralThree.ClockedCoveredExtras

@[expose] public section

/-! # Carrier-uniform extra-edge estimates for actual terminal outcomes -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedNonhaltingLeafExtras

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedResultAmbiguity ActualDeclaredNormalization ClockedCoveredExtras
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

def threshold (p : Parameters) (ε : ℝ) (W : ℕ) : ℝ :=
  min (ClockedNonhaltingNearAtoms.threshold p ε W) (ClockedUnifiedAmbiguity.penalty p*ε)

theorem threshold_pos (p : Parameters) (ε : ℝ) (hε : 0 < ε) (W : ℕ) :
    0 < threshold p ε W :=
  lt_min (ClockedNonhaltingNearAtoms.threshold_pos p ε hε W)
    (mul_pos (ClockedUnifiedAmbiguity.penalty_pos p) hε)

universe u
variable (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

include hβ in
theorem result_bounds (R : ReductionResult p β (Data := Data))
    (ε : ℝ) (hε : 0 < ε) (W : ℕ) (hW : 32/ε ≤ (W:ℝ))
    (hnear : p.scalar.macroMaximum-threshold p ε W ≤ R.score) :
    (R.outerGraph.edgeDifference (ClockedCandidateBaseline.graph p R.outerGraph)).edgePolynomial
      R.terminal.weights ≤ 2*ε ∧ activeMass p β R ≤ 2*ε := by
  have hnear' : p.scalar.macroMaximum-ClockedNonhaltingNearAtoms.threshold p ε W ≤ R.score :=
    (sub_le_sub_left (min_le_left _ _) _).trans hnear
  have hsmall := fun a k ha hk =>
    (ClockedNonhaltingNearAtoms.result_indexed_lt p β hβ R ε hε W hW hnear' a k ha hk).le
  have hgap := ClockedUnifiedAmbiguity.result_deficit p β p.scalar.macroMaximum le_rfl
    (ClockedNonhaltingBounds.decorated p β hβ) R
  have ht : threshold p ε W ≤ ClockedUnifiedAmbiguity.penalty p*ε := min_le_right _ _
  have hw : ambiguousMass (codePairs p.scalar.codes) R.outerGraph
      (fun a => R.terminal.weights (.inr a)) ≤ ε := by
    have hp := ClockedUnifiedAmbiguity.penalty_pos p
    nlinarith
  have ho := result_extra_le p β R ε hε.le hsmall
  have ha := result_active_le p β R ε hε.le hsmall
  constructor <;> linarith

end TuranUniversality.StructuralThree.ClockedNonhaltingLeafExtras
