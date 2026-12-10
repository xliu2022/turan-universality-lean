module

public import TuranUniversality.StructuralThree.ClockedIndependentSamples
public import TuranUniversality.StructuralThree.ClockedResultUniformTemplate
public import TuranUniversality.StructuralThree.ClassSamplingHeavyClasses

/-!
# Fixed macroscopic selected classes of actual covered clocked samples

The class carrier is determined by the original graph and weights.  Each
good sample identifies it bijectively with the canonical core plus the
single neutral role.  The original endpoint class is sent to the actual
canonical payload position.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampledHeavyClasses

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  RootedGraphSplit FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ClockedResultAmbiguity ClockedResultClosedCore ClockedIndependentSamples

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)

def macroClasses (t : ℝ) : Finset (Option Label) :=
  ClassSamplingHeavyClasses.heavyClasses (classMap p H c) (dataWeights p x) S t

def macroSlot (t : ℝ) (j : ↥(macroClasses p H x c S t)) : Slot S N :=
  ClassSamplingHeavyClasses.selectedSlot (classMap p H c) (dataWeights p x) S N t j

def samplePoint (ω : Slot S N → Data) (t : ℝ) (j : ↥(macroClasses p H x c S t)) : Data :=
  ω (macroSlot p H x c S N t j)

def classEmbedding (ω : Slot S N → Data) (hcover : Covered p H x c S N ω)
    (t : ℝ) (ht : 0 < t) : ↥(macroClasses p H x c S t) ↪ Data :=
  ClassSamplingHeavyClasses.classEmbedding (classMap p H c) (dataWeights p x) S N
    (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
    (RootShadow.adjacent_irrefl _) ω hcover t ht

theorem samplePoint_class (hx : ProbabilityWeights x) (a₀ : Data) (ω : Slot S N → Data)
    (hω : Supported p H x c S N a₀ ω) (t : ℝ) (ht : 0 < t)
    (j : ↥(macroClasses p H x c S t)) :
    classMap p H c (samplePoint p H x c S N ω t j) = j.val :=
  ClassSamplingSupport.selected_point_mem (classMap p H c) (dataWeights p x)
    (fun a => hx.1 (.inr a)) S N a₀ ω hω
    ⟨j.val,(Finset.mem_filter.mp j.property).1⟩
    (ht.trans_le (Finset.mem_filter.mp j.property).2)

theorem heavy_set_eq (hx : ProbabilityWeights x) (ω : Slot S N → Data)
    (hcover : Covered p H x c S N ω) (t : ℝ) (ht : 0 < t)
    (hres : mass (residual (classMap p H c) (dataWeights p x) S)/(N:ℝ) < t) :
    (Finset.univ.filter fun b => t ≤ weights p H x c S N ω (.inr b)) =
      Finset.univ.image (classEmbedding p H x c S N ω hcover t ht) :=
  ClassSamplingHeavyClasses.heavy_set_eq (classMap p H c) (dataWeights p x) S N
    (fun a => hx.1 (.inr a)) (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
    (RootShadow.adjacent_irrefl _) ω hcover t ht hres

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (hx : ProbabilityWeights x) (ha : 0 < payloadMass p H x) (hN : 0 < N) (hS : none ∈ S)
  (a₀ : Data) (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω)
  (hcover : Covered p H x c S N ω)

variable (A : History p β) (C : Selection p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) A)
  (d : Carrier p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover))
  (hd : declaredKind p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) d = StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))

theorem exists_named_equiv_of_heavy_eq (t : ℝ) (ht : 0 < t)
    (hres : mass (residual (classMap p H c) (dataWeights p x) S)/(N:ℝ) < t)
    (hnamed : Selection.heavyData (R := (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) t = Finset.univ.image (C.namedDataEmbedding d hd)) :
    ∃ e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit),
      ∀ j,samplePoint p H x c S N ω t j = C.namedDataEmbedding d hd (e j) := by
  have hs := heavy_set_eq p H x c S N hx ω hcover t ht hres
  change Selection.heavyData (R := (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) t =
    Finset.univ.image (classEmbedding p H x c S N ω hcover t ht) at hs
  exact ClassSamplingHeavyClasses.exists_equiv_of_image_eq
    (classEmbedding p H x c S N ω hcover t ht) (C.namedDataEmbedding d hd) (hs.symm.trans hnamed)

theorem macroClasses_card_of_heavy_eq (t : ℝ) (ht : 0 < t)
    (hres : mass (residual (classMap p H c) (dataWeights p x) S)/(N:ℝ) < t)
    (hnamed : Selection.heavyData (R := (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover)) t = Finset.univ.image (C.namedDataEmbedding d hd)) :
    (macroClasses p H x c S t).card = Fintype.card (Core A)+1 := by
  obtain ⟨e,_⟩ := exists_named_equiv_of_heavy_eq p H x c S N β hH hx ha hN hS a₀ ω hω hcover
    A C d hd t ht hres hnamed
  have he := Fintype.card_congr e
  simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_unit] using he

theorem payload_point (hC : C.HasBounds) :
    C.originalEmbedding CylinderPhysicalModel.payload = picked S N hS ω := by
  have he := (C.original_active hC).symm
  change some (toOriginal p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) C.active) = some (picked S N hS ω) at he
  change toOriginal p β (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover) (C.comparison.embedding CylinderPhysicalModel.payload) = _
  rw [C.comparison.payload_eq]
  exact Option.some.inj he

theorem payload_class (hC : C.HasBounds) (t : ℝ)
    (hcore : t ≤ (ClockedIndependentSamples.result p H x c S N β hH hx ha hN hS a₀ ω hω hcover).terminal.weights (.inr (C.originalEmbedding CylinderPhysicalModel.payload)))
    (e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit))
    (he : ∀ j,samplePoint p H x c S N ω t j = C.namedDataEmbedding d hd (e j)) :
    ∃ j : ↥(macroClasses p H x c S t), j.val = none ∧ e j = Sum.inl CylinderPhysicalModel.payload := by
  have hpoint := payload_point p H x c S N β hH hx ha hN hS a₀ ω hω hcover A C hC
  have hm : t ≤ payloadMass p H x := by
    rw [hpoint] at hcore
    exact hcore.trans_eq (picked_weight p H x c S N hx ha hS a₀ ω hω)
  have hj : none ∈ macroClasses p H x c S t := by
    apply Finset.mem_filter.mpr
    refine ⟨hS,?_⟩
    rw [cell_mass_payload]
    exact hm
  let j : ↥(macroClasses p H x c S t) := ⟨none,hj⟩
  refine ⟨j,rfl,?_⟩
  apply (C.namedDataEmbedding d hd).injective
  calc
    C.namedDataEmbedding d hd (e j) = samplePoint p H x c S N ω t j := (he j).symm
    _ = picked S N hS ω := rfl
    _ = C.namedDataEmbedding d hd (Sum.inl CylinderPhysicalModel.payload) := hpoint.symm

end TuranUniversality.StructuralThree.ClockedSampledHeavyClasses
