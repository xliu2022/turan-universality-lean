module

public import TuranUniversality.StructuralThree.ClockedSampledHeavyClasses
public import TuranUniversality.StructuralThree.ClockedResultNamedPalette
public import TuranUniversality.StructuralThree.ClockedArrayReadback
public import TuranUniversality.StructuralThree.IndependentArraySelection

@[expose] public section

/-! # Genuine sampled macro classes satisfy the actual finite-array identities -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampleArrayInvariants

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedSampledHeavyClasses FiniteIndependentSamples IndependentVectorSampling
  ClassRepresentativeSampling ClockedIndependentSamples FiniteArrayComparisons

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

universe u v
variable (p : Parameters) (β : BinaryWord) (A : History p β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label)
  (S : Finset (Option Label)) (N : ℕ) (t : ℝ)

local notation "I" => {j : Option Label // j ∈ macroClasses p H x c S t}

def sampleArray (ω : Slot S N → Data) :=
  IndependentArraySelection.lift (ω ∘ macroSlot p H x c S N t)

def degree : Fin 7 → I → Data → ℝ :=
  fun e _ a => ClockedFiniteArray.degree p e (ClockedCandidateBaseline.kind p H a)

def Invariants (ω : Slot S N → Data) : Prop :=
  TotalGood (fun _ : I => 1) (ClockedArrayReadback.packetType p H)
    (fun k => (ClockedFiniteArray.kindCount p A k : ℝ)) (sampleArray p H x c S N t ω) ∧
  DegreeGood (ClockedArrayReadback.array p H) (degree p H x c S t)
    (sampleArray p H x c S N t ω)

theorem macroSlot_injective : Function.Injective (macroSlot p H x c S N t) := by
  intro a b h
  apply Subtype.ext
  dsimp only [macroSlot,ClassSamplingHeavyClasses.selectedSlot] at h
  exact congrArg (fun j : ↥S => j.val) (Sum.inl.inj h)

theorem invariants_of_named_palette (phase : Bool) (ω : Slot S N → Data)
    (f : ClockedFiniteArray.Slot p A ↪ Data)
    (e : I ≃ ClockedFiniteArray.Slot p A)
    (he : ∀ j,samplePoint p H x c S N ω t j = f (e j))
    (hpalette : (ClockedRawLaw.outerGraph p H).pullback (RootedDataEmbedding.embedding f) =
      (ClockedFiniteArray.presentation p A phase).graph) :
    Invariants p β A H x c S N t ω := by
  have hk (j : I) : ClockedCandidateBaseline.kind p H
      (samplePoint p H x c S N ω t j) = ClockedFiniteArray.kind p A (e j) := by
    rw [he j]
    have hh := ClockedArrayReadback.kind_of_named_palette p A phase
      (ClockedRawLaw.outerGraph p H) f hpalette (e j)
    rwa [ClockedCandidateBaseline.kind_normalized] at hh
  have hr (b : Fin 7) (j k : I) : ClockedArrayReadback.entry p H b
      (samplePoint p H x c S N ω t j) (samplePoint p H x c S N ω t k) =
        ClockedFiniteArray.entry p A phase b (e j) (e k) := by
    rw [he j,he k,← ClockedArrayReadback.entry_normalized p H b (f (e j)) (f (e k))]
    exact ClockedArrayReadback.entry_of_named_palette p A phase
      (ClockedRawLaw.outerGraph p H) f hpalette b (e j) (e k)
  have h := ClockedFiniteArray.transported_invariants p A e phase
    (fun j => ClockedCandidateBaseline.kind p H (samplePoint p H x c S N ω t j))
    (fun b j k => ClockedArrayReadback.entry p H b
      (samplePoint p H x c S N ω t j) (samplePoint p H x c S N ω t k)) hk hr
  exact h

end TuranUniversality.StructuralThree.ClockedSampleArrayInvariants
