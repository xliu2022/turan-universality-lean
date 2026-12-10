module

public import TuranUniversality.StructuralThree.ClockedSampledHeavyClasses
public import TuranUniversality.StructuralThree.ClockedResultNonNamed

/-!
# Original class masses outside the actual macroscopic core

A supported covered sample records the original mass of each selected
class exactly.  The quantitative small-atom conclusion therefore applies
to every selected class outside the fixed macroscopic class set.  Combining
this with the selection cutoff controls all remaining original classes.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampledSmallClasses

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  IndependentVectorSampling ClassRepresentativeSampling ClockedResultAmbiguity
  ClockedResultClosedCore ClockedIndependentSamples ClockedSampledHeavyClasses

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)
  (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x) (hN : 0 < N) (hS : none ∈ S)
  (a₀ : Data) (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω)
  (hcover : Covered p H x c S N ω) (A : History p β)
  (C : Selection p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) A)
  (d : Carrier p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover))
  (hd : declaredKind p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) d =
    StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))
  (t ε : ℝ) (hε : 0 ≤ ε)
  (hamb : ambiguity p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) ≤ ε)
  (hsquares : ∀ I : Finset Data,
    (∀ b ∈ I,∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates (codePairs p.scalar.codes) (ClockedRawLaw.outerGraph p H) b = {k} ∧
        k ≠ StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) →
    ∑ b ∈ I,(C.originalExteriorWeight b)^2 ≤ ε)
  (hnamed : Selection.heavyData
    (R := ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) t =
      Finset.univ.image (C.namedDataEmbedding d hd))

include hε hamb hsquares hnamed in
theorem selected_mass_le_of_not_macro (j : ↥S)
    (hj : j.val ∉ macroClasses p H x c S t) :
    mass (cell (classMap p H c) (dataWeights p x) j.val) ≤ ε + Real.sqrt ε := by
  by_cases hpos : 0 < mass (cell (classMap p H c) (dataWeights p x) j.val)
  swap
  · exact (le_of_not_gt hpos).trans (add_nonneg hε (Real.sqrt_nonneg ε))
  have hw :
      (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover).terminal.weights
        (.inr (ω (.inl j))) = mass (cell (classMap p H c) (dataWeights p x) j.val) :=
    ClassSamplingSupport.selected_point_mass (classMap p H c) (dataWeights p x)
      (fun a => hx.1 (.inr a)) S N a₀ ω hω j hpos
  have hnot : ω (.inl j) ∉ Finset.univ.image (C.namedDataEmbedding d hd) := by
    intro hm
    rw [← hnamed] at hm
    have hb := (Finset.mem_filter.mp hm).2
    rw [hw] at hb
    exact hj (Finset.mem_filter.mpr ⟨j.property,hb⟩)
  have he := C.original_weight_le_of_not_named d hd ε hε hamb hsquares (ω (.inl j)) hnot
  rwa [hw] at he

include hε hamb hsquares hnamed in
theorem outside_macro_mass_le (τ : ℝ)
    (hunselected : ∀ j, j ∉ S → mass (cell (classMap p H c) (dataWeights p x) j) ≤ τ)
    (j : Option Label) (hj : j ∉ macroClasses p H x c S t) :
    mass (cell (classMap p H c) (dataWeights p x) j) ≤ max τ (ε + Real.sqrt ε) := by
  by_cases hm : j ∈ S
  · exact (selected_mass_le_of_not_macro p H x c S N β hH hx ha hN hS a₀ ω hω hcover
      A C d hd t ε hε hamb hsquares hnamed ⟨j,hm⟩ hj).trans (le_max_right _ _)
  · exact (hunselected j hm).trans (le_max_left _ _)

end TuranUniversality.StructuralThree.ClockedSampledSmallClasses
