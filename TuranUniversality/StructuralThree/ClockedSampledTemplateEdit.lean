module

public import TuranUniversality.StructuralThree.ClockedSampledRoles
public import TuranUniversality.StructuralThree.ClockedReservoirArrayTransport

/-!
# Fixed reference templates approximate every agreeing good sample

The reference remains fixed on the unchanged original carrier.  Agreement
of the finite macroscopic type-and-incidence arrays identifies its whole
declared-support palette with the actual physical patch.  The only cost
in passing back to all original sample vertices is their ambiguity mass.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampledTemplateEdit

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClassRepresentativeSampling ClockedResultAmbiguity ClockedResultClosedCore
  ClockedIndependentSamples ClockedSampledHeavyClasses ClockedReservoirArrayTransport

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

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
  (t : ℝ) (ht : 0 < t)
  (e₀ e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit))
  (he : ∀ j,samplePoint p H x c S N ω t j = C.namedDataEmbedding d hd (e j))
  (phase₀ : Bool)
  (hkind : ∀ j,ClockedFiniteArray.kind p A (e₀ j) = ClockedFiniteArray.kind p A (e j))
  (hbits : ∀ m i j,ClockedFiniteArray.entry p A phase₀ m (e₀ i) (e₀ j) =
    ClockedFiniteArray.entry p A C.phase m (e i) (e j))

include ht he hkind hbits in
theorem reference_pullback_eq (hC : C.HasBounds) :
    (ClockedReferenceRoles.outerTemplate p H x c S t A e₀ phase₀).pullback
      (ClockedResultEditTransfer.declaredEmbedding p β
        (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) =
      C.physicalPatch := by
  let f : (Core A ⊕ Unit) ≃ (Core A ⊕ Unit) := e.symm.trans e₀
  have hk : ∀ a,ClockedFiniteArray.kind p A (f a) = ClockedFiniteArray.kind p A a := by
    intro a
    simpa only [f,Equiv.trans_apply,Equiv.apply_symm_apply] using hkind (e.symm a)
  have hb : ∀ m a b,ClockedFiniteArray.entry p A phase₀ m (f a) (f b) =
      ClockedFiniteArray.entry p A C.phase m a b := by
    intro m a b
    simpa only [f,Equiv.trans_apply,Equiv.apply_symm_apply] using hbits m (e.symm a) (e.symm b)
  have hs : ∀ j,ClockedReferenceRoles.slotRole p A (e₀ j) =
      Sum.map (coreEquiv p A A f hk) id (ClockedReferenceRoles.slotRole p A (e j)) := by
    intro j
    have heq : f (e j) = e₀ j := by simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [← heq]
    cases e j with
    | inl i => rw [coreEquiv_inl p A A f hk i]; rfl
    | inr u => cases u; rw [neutral_fixed p A A f hk]; rfl
  have hr := ClockedSampledRoles.reference_declaredRole p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd t ht e₀ e he (coreEquiv p A A f hk) hs
  have hp := pattern_graph_eq p A A f hk C.phase phase₀ hb C.declaredRole
  change (CompletedRolePattern.pattern (presentation p A phase₀)).graph
      (Sum.map id (Sum.map (coreEquiv p A A f hk) id) ∘ C.declaredRole) =
    (CompletedRolePattern.pattern (presentation p A C.phase)).graph C.declaredRole at hp
  change ((CompletedRolePattern.pattern (presentation p A phase₀)).graph
    (ClockedReferenceRoles.role p H x c S t A e₀)).pullback _ = _
  rw [FiniteRolePattern.graph_pullback,hr,hp,← C.physicalPatch_eq_roleGraph hC]

include ht he hkind hbits in
theorem edit_le_declared_add_ambiguity (hC : C.HasBounds) :
    ((ClockedRawLaw.outerGraph p H).edgeSymmDifference
      (ClockedReferenceRoles.outerTemplate p H x c S t A e₀ phase₀)).edgePolynomial
        (weights p H x c S N ω) ≤
      ((graph p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)).edgeSymmDifference
        C.physicalPatch).edgePolynomial
          (originalDeclaredWeight p β
            (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) +
      ambiguity p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) := by
  have hh := ClockedResultEditTransfer.edit_le_declared_add_ambiguity p β
    (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)
    (ClockedReferenceRoles.outerTemplate p H x c S t A e₀ phase₀)
  rw [reference_pullback_eq p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd t ht e₀ e he phase₀ hkind hbits hC] at hh
  exact hh

include ht he hkind hbits in
theorem edit_lt (hC : C.HasBounds) (ε : ℝ)
    (hedit : ((graph p β
      (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)).edgeSymmDifference
        C.physicalPatch).edgePolynomial (originalDeclaredWeight p β
          (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) < ε)
    (hamb : ambiguity p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) < ε) :
    ((ClockedRawLaw.outerGraph p H).edgeSymmDifference
      (ClockedReferenceRoles.outerTemplate p H x c S t A e₀ phase₀)).edgePolynomial
        (weights p H x c S N ω) < 2*ε := by
  have hh := edit_le_declared_add_ambiguity p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd t ht e₀ e he phase₀ hkind hbits hC
  linarith

end TuranUniversality.StructuralThree.ClockedSampledTemplateEdit
