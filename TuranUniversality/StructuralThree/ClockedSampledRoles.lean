module

public import TuranUniversality.StructuralThree.ClockedReferenceRoles
public import TuranUniversality.StructuralThree.ClockedResultRoles
public import TuranUniversality.StructuralThree.ClockedResultEditTransfer

/-!
# Actual sample roles agree with the fixed original reference roles

A positive point in a selected class is its sampled representative.
Consequently, the fixed reference assignment agrees on every declared
sample vertex with the actual leaf assignment, up to its finite core
relabeling.  Nonmacroscopic vertices retain their original candidate kind.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampledRoles

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  IndependentVectorSampling ClassRepresentativeSampling ClockedResultAmbiguity
  ClockedResultClosedCore ClockedIndependentSamples ClockedSampledHeavyClasses

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)

theorem positive_point_eq_samplePoint (hx : ProbabilityWeights x) (a₀ : Data)
    (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω) (t : ℝ)
    (b : Data) (hb : 0 < weights p H x c S N ω (.inr b))
    (hm : classMap p H c b ∈ macroClasses p H x c S t) :
    b = samplePoint p H x c S N ω t ⟨classMap p H c b,hm⟩ := by
  let j : ↥S := ⟨classMap p H c b,(Finset.mem_filter.mp hm).1⟩
  have hw := ClassSamplingSupport.sampled_on_selected_cell (classMap p H c) (dataWeights p x)
    (fun a => hx.1 (.inr a)) S N a₀ ω hω j b rfl
  by_contra hn
  have hne : ω (.inl j) ≠ b := Ne.symm hn
  rw [ite_eq_right hne] at hw
  exact (ne_of_gt hb) hw

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x) (hN : 0 < N) (hS : none ∈ S)
  (a₀ : Data) (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω)
  (hcover : Covered p H x c S N ω) (A : History p β)
  (C : Selection p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) A)
  (d : Carrier p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover))
  (hd : declaredKind p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) d =
    StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))

theorem reference_named (t : ℝ) (ht : 0 < t)
    (e₀ e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit))
    (he : ∀ j,samplePoint p H x c S N ω t j = C.namedDataEmbedding d hd (e j))
    (v : Core A ⊕ Unit) :
    ClockedReferenceRoles.role p H x c S t A e₀ (.inr (C.namedDataEmbedding d hd v)) =
      Sum.inr (ClockedReferenceRoles.slotRole p A (e₀ (e.symm v))) := by
  have hh := ClockedReferenceRoles.role_samplePoint p H x c S t A e₀ N hx a₀ ω hω ht (e.symm v)
  rwa [he,e.apply_symm_apply] at hh

theorem reference_declaredRole (t : ℝ) (ht : 0 < t)
    (e₀ e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit))
    (he : ∀ j,samplePoint p H x c S N ω t j = C.namedDataEmbedding d hd (e j))
    (f : Core A ≃ Core A)
    (hslots : ∀ j,ClockedReferenceRoles.slotRole p A (e₀ j) =
      Sum.map f id (ClockedReferenceRoles.slotRole p A (e j))) :
    ClockedReferenceRoles.role p H x c S t A e₀ ∘
      ClockedResultEditTransfer.declaredEmbedding p β
        (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) =
      Sum.map id (Sum.map f id) ∘ C.declaredRole := by
  funext v
  cases v with
  | inl r => rfl
  | inr b =>
    by_cases hb : b ∈ Finset.univ.image (C.namedDeclaredDataEmbedding d hd)
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hb
      have hpoint :
          toOriginal p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)
            (C.namedDeclaredDataEmbedding d hd s) = C.namedDataEmbedding d hd s := by
        cases s <;> rfl
      change ClockedReferenceRoles.role p H x c S t A e₀ (.inr _) = _
      rw [hpoint,reference_named p H x c S N β hH hx ha hN hS a₀ ω hω hcover A C d hd t ht e₀ e he]
      change Sum.inr (ClockedReferenceRoles.slotRole p A (e₀ (e.symm s))) =
        Sum.map id (Sum.map f id) (C.declaredRole (C.namedDeclaredRootEmbedding d hd (.inr s)))
      rw [C.declaredRole_named d hd,hslots,e.apply_symm_apply]
      rfl
    · have hm :
          classMap p H c (toOriginal p β
            (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) b) ∉
              macroClasses p H x c S t := by
        intro hj
        have hpos : 0 < weights p H x c S N ω (.inr
            (toOriginal p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) b)) :=
          (ProtectedReducedBridge.mem_dataSupport _ _).mp b.val.property
        have hp := positive_point_eq_samplePoint p H x c S N hx a₀ ω hω t _ hpos hj
        rw [he] at hp
        apply hb
        refine Finset.mem_image.mpr ⟨e ⟨_,hj⟩,Finset.mem_univ _,?_⟩
        apply (toOriginal p β
          (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)).injective
        have hh : ∀ s : Core A ⊕ Unit,
            toOriginal p β _ (C.namedDeclaredDataEmbedding d hd s) = C.namedDataEmbedding d hd s := by
          intro s
          cases s <;> rfl
        exact (hh _).trans hp.symm
      have hc : b ∉ Finset.univ.image C.comparison.embedding := by
        rintro h
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        exact hb (Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,hi⟩)
      have hk := ClockedCandidateBaseline.kind_of_declared p (ClockedRawLaw.outerGraph p H)
        (toOriginal p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) b)
        (declaredKind p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) b)
        (original_declared p β _ b)
      rw [ClockedCandidateBaseline.kind_normalized] at hk
      change Sum.inr (ClockedReferenceRoles.dataRole p H x c S t A e₀ _) =
        Sum.inr (Sum.map f id (C.declaredDataRole b))
      rw [ClockedReferenceRoles.dataRole_of_not_macro p H x c S t A e₀ _ hm,
        hk,C.declaredDataRole_exterior b hc]
      rfl

end TuranUniversality.StructuralThree.ClockedSampledRoles
