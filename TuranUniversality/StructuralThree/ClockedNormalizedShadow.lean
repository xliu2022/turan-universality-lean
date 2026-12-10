module

public import TuranUniversality.StructuralThree.ActualOuterObjective
public import TuranUniversality.StructuralThree.ActualClusterErrors
public import TuranUniversality.StructuralThree.ClockedActiveRigidity

@[expose] public section

/-! # Actual normalized kernels on the unchanged original carrier

Code and block completion preserve the Boolean root shadow, although they
may increase its weighted kernel.  The completed kernel is bounded by the
original shadow indicator at every original probability weighting.  Its
entire original endpoint block vanishes by the compiled endpoint law.
These are the hypotheses used by the independent original-class sampler.
-/

namespace TuranUniversality.StructuralThree.ClockedNormalizedShadow

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3)

theorem isOuter : RootShadow.IsOuter (ClockedRawLaw.outerGraph p H) :=
  DecodedPatternOperations.isOuter_normalize _ _ _ (outer_isOuter H)

theorem shadow_iff (a b : Data) :
    RootShadow.Adjacent (ClockedRawLaw.outerGraph p H) a b ↔ RootShadow.Adjacent H a b :=
  (DecodedPatternOperations.shadow_normalize _ _ _ a b).trans
    (RootShadow.adjacent_outerGraph_iff H a b)

omit [DecidableEq Data] in
theorem probability_split (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ProbabilityWeights (Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a))) := by
  have he : Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a)) = x := by
    funext v
    cases v <;> rfl
  rw [he]
  exact hx

omit [DecidableEq Data] in
theorem rootMass_le_one (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    (∑ r, x (.inl r)) ≤ 1 := by
  have hd : 0 ≤ ∑ a : Data, x (.inr a) := Finset.sum_nonneg (fun a _ => hx.1 (.inr a))
  have hs : (∑ r, x (.inl r)) + (∑ a, x (.inr a)) = 1 := by
    simpa only [Fintype.sum_sum_type] using hx.2
  linarith

theorem kernel_nonneg (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (a b : Data) :
    0 ≤ ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)) a b :=
  ActualShadowKernel.kernel_nonneg _ _ (fun r => hx.1 (.inl r)) a b

theorem kernel_le_one (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (a b : Data) :
    ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)) a b ≤ 1 :=
  ActualClusterErrors.kernel_le_one _ _ (fun r => hx.1 (.inl r)) (rootMass_le_one p x hx) a b

/-- The upper indicator is computed in the original graph, not a new
completion or a sampled leaf. -/
theorem kernel_le_shadow (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (a b : Data) :
    ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)) a b ≤
      if RootShadow.Adjacent H a b then 1 else 0 := by
  by_cases hab : RootShadow.Adjacent H a b
  · simpa only [hab,ite_true] using kernel_le_one p H x hx a b
  · have hn : ¬ RootShadow.Adjacent (ClockedRawLaw.outerGraph p H) a b :=
      fun h => hab ((shadow_iff p H a b).mp h)
    simp only [hab,ite_false,ActualClusterErrors.kernel_zero_of_nonadjacent _ _ a b hn,le_refl]

theorem edgePolynomial_eq (x : p.Roots ⊕ Data → ℝ) :
    (ClockedRawLaw.outerGraph p H).edgePolynomial x =
      QuadraticKernelTwins.objective
        (ActualShadowKernel.constant (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)))
        (ActualShadowKernel.linear (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)))
        (ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (.inl r)))
        (fun a => x (.inr a)) := by
  have he : Sum.elim (fun r => x (.inl r)) (fun a => x (.inr a)) = x := by
    funext v
    cases v <;> rfl
  simpa only [he] using ActualOuterObjective.edgePolynomial_eq
    (ClockedRawLaw.outerGraph p H) (isOuter p H) (fun r => x (.inl r)) (fun a => x (.inr a))

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

include hH in
theorem endpoint_nonadjacent (a : Data) (ha : a ∈ endpointData H)
    (b : Data) (hb : b ∈ endpointData H) :
    ¬ RootShadow.Adjacent (ClockedRawLaw.outerGraph p H) a b := by
  by_cases hab : a = b
  · subst b
    exact RootShadow.adjacent_irrefl _ a
  · exact (ClockedActiveRigidity.model p β H hH).normalize.endpoint.shadow_independent a ha b hb hab

include hH in
theorem kernel_endpoint_zero (z : p.Roots → ℝ) (a : Data) (ha : a ∈ endpointData H)
    (b : Data) (hb : b ∈ endpointData H) :
    ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) z a b = 0 :=
  ActualClusterErrors.kernel_zero_of_nonadjacent _ z a b
    (endpoint_nonadjacent p H β hH a ha b hb)

end TuranUniversality.StructuralThree.ClockedNormalizedShadow
