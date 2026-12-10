module

public import TuranUniversality.StructuralThree.ClockedRawMargins
public import TuranUniversality.StructuralThree.ClockedCompletionLoss

/-!
# Original-weight stability with varying finite carriers

The original host and its original probability weighting are retained at
every index.  Actual ambiguity and missing permitted-code losses vanish,
and the uniform root and singleton-candidate margins hold eventually.
No support restriction or selected reduction outcome occurs in the result.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedRawStability

open scoped Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ActualDeclaredNormalization

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : ℕ → Type u} [∀ n, Fintype (Data n)] [∀ n, DecidableEq (Data n)]
  (H : ∀ n, RGraph (p.Roots ⊕ Data n) 3) (x : ∀ n, p.Roots ⊕ Data n → ℝ)
  (hH : ∀ n, RootedGraphPatterns.Free (p.rootedFamily β) (H n))
  (hx : ∀ n, ProbabilityWeights (x n))
  (hscore : Tendsto (fun n => (H n).edgePolynomial (x n)) atTop (𝓝 F))

include hF hbound hH hx hscore in
theorem ambiguity_tendsto_zero :
    Tendsto (fun n => ambiguousMass (codePairs p.scalar.codes) (H n)
      (fun a => x n (.inr a))) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => by
      rw [ActualCandidateMass.ambiguous_eq]
      exact ActualCandidateMass.mass_nonneg _ _ _ _ (fun a => (hx n).1 (.inr a)))
    (fun n => ClockedRawAmbiguity.mass_le_deficit p β F hF hbound (H n) (x n) (hH n) (hx n))
  have h := ((show Tendsto (fun _ : ℕ => F) atTop (𝓝 F) from tendsto_const_nhds).sub hscore).div_const
    (ClockedCoveredAmbiguity.penalty p F)
  simpa only [sub_self, zero_div] using h

include hF hbound hH hx hscore in
theorem normalizationLoss_tendsto_zero :
    Tendsto (fun n => ClockedCompletionLoss.normalizationLoss p (H n) (x n)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => (ClockedCompletionLoss.loss_nonneg p (H n) (x n) (hx n).1).2)
    (fun n => (ClockedCompletionLoss.losses_le_deficit p β F hF.le hbound (H n) (hH n) (x n) (hx n)).2.2)
  simpa only [sub_self] using
    (show Tendsto (fun _ : ℕ => F) atTop (𝓝 F) from tendsto_const_nhds).sub hscore

include hF hbound hH hx hscore in
theorem codeLoss_tendsto_zero :
    Tendsto (fun n => ClockedCompletionLoss.codeLoss p (H n) (x n)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => (ClockedCompletionLoss.loss_nonneg p (H n) (x n) (hx n).1).1)
    (fun n => ClockedCompletionLoss.codeLoss_le_normalizationLoss p (H n) (x n) (hx n).1)
  exact normalizationLoss_tendsto_zero p β F hF hbound H x hH hx hscore

include hF hbound hH hx hscore in
theorem eventually_margins :
    ∀ᶠ n in atTop,
      (∀ r, 15 / (32 * (Fintype.card p.Roots : ℝ)) < x n (.inl r)) ∧
      (∀ A : p.PhysicalKinds, 7 / (64 * (Fintype.card p.Roots : ℝ)) ≤
        ActualCandidateMass.mass (codePairs p.scalar.codes) (H n) (fun C => C = {A})
          (fun a => x n (.inr a))) := by
  have ht := ClockedRawMargins.tolerance_pos p F hF
  have hn := (tendsto_order.1 hscore).1 (F - ClockedRawMargins.tolerance p F) (by linarith)
  filter_upwards [hn] with n hn
  exact ClockedRawMargins.margins_of_near p β F hF hbound (H n) (hH n) (x n) (hx n) hn.le

end TuranUniversality.StructuralThree.ClockedRawStability
