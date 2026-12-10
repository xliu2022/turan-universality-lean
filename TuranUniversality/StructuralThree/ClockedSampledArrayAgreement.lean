module

public import TuranUniversality.StructuralThree.ClockedSampleArrayInvariants

/-! # Equality of the literal sampled array fixes all canonical palette data -/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSampledArrayAgreement

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedSampledHeavyClasses ClassRepresentativeSampling ClockedIndependentSamples
  ClockedSampleArrayInvariants FiniteArrayApproximation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u v
variable (p : Parameters) {β : BinaryWord} (A : History p β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label)
  (S : Finset (Option Label)) (N : ℕ) (t : ℝ)

local notation "I" => {j : Option Label // j ∈ macroClasses p H x c S t}

theorem kind_at (phase : Bool) (ω : Slot S N → Data)
    (f : (Core A ⊕ Unit) ↪ Data) (e : I ≃ (Core A ⊕ Unit))
    (he : ∀ j,samplePoint p H x c S N ω t j = f (e j))
    (hpalette : (ClockedRawLaw.outerGraph p H).pullback (RootedDataEmbedding.embedding f) =
      (ClockedFiniteArray.presentation p A phase).graph) (j : I) :
    ClockedCandidateBaseline.kind p H (samplePoint p H x c S N ω t j) =
      ClockedFiniteArray.kind p A (e j) := by
  rw [he]
  have hh := ClockedArrayReadback.kind_of_named_palette p A phase
    (ClockedRawLaw.outerGraph p H) f hpalette (e j)
  rwa [ClockedCandidateBaseline.kind_normalized] at hh

theorem entry_at (phase : Bool) (ω : Slot S N → Data)
    (f : (Core A ⊕ Unit) ↪ Data) (e : I ≃ (Core A ⊕ Unit))
    (he : ∀ j,samplePoint p H x c S N ω t j = f (e j))
    (hpalette : (ClockedRawLaw.outerGraph p H).pullback (RootedDataEmbedding.embedding f) =
      (ClockedFiniteArray.presentation p A phase).graph) (m : Fin 7) (i j : I) :
    ClockedArrayReadback.entry p H m
      (samplePoint p H x c S N ω t i) (samplePoint p H x c S N ω t j) =
      ClockedFiniteArray.entry p A phase m (e i) (e j) := by
  rw [he,he,← ClockedArrayReadback.entry_normalized]
  exact ClockedArrayReadback.entry_of_named_palette p A phase
    (ClockedRawLaw.outerGraph p H) f hpalette m (e i) (e j)

theorem canonical_agreement (phase₀ phase : Bool) (ω₀ ω : Slot S N → Data)
    (f₀ f : (Core A ⊕ Unit) ↪ Data) (e₀ e : I ≃ (Core A ⊕ Unit))
    (he₀ : ∀ j,samplePoint p H x c S N ω₀ t j = f₀ (e₀ j))
    (he : ∀ j,samplePoint p H x c S N ω t j = f (e j))
    (hpalette₀ : (ClockedRawLaw.outerGraph p H).pullback (RootedDataEmbedding.embedding f₀) =
      (ClockedFiniteArray.presentation p A phase₀).graph)
    (hpalette : (ClockedRawLaw.outerGraph p H).pullback (RootedDataEmbedding.embedding f) =
      (ClockedFiniteArray.presentation p A phase).graph)
    (harray : arrayValue (ClockedArrayReadback.packetType p H) (ClockedArrayReadback.array p H)
        (sampleArray p H x c S N t ω) =
      arrayValue (ClockedArrayReadback.packetType p H) (ClockedArrayReadback.array p H)
        (sampleArray p H x c S N t ω₀)) :
    (∀ j,ClockedFiniteArray.kind p A (e₀ j) = ClockedFiniteArray.kind p A (e j)) ∧
    (∀ m i j,ClockedFiniteArray.entry p A phase₀ m (e₀ i) (e₀ j) =
      ClockedFiniteArray.entry p A phase m (e i) (e j)) := by
  constructor
  · intro j
    have hh := congrArg (fun z => z.1 j) harray
    change ClockedCandidateBaseline.kind p H (samplePoint p H x c S N ω t j) =
      ClockedCandidateBaseline.kind p H (samplePoint p H x c S N ω₀ t j) at hh
    exact (kind_at p A H x c S N t phase₀ ω₀ f₀ e₀ he₀ hpalette₀ j).symm.trans
      (hh.symm.trans (kind_at p A H x c S N t phase ω f e he hpalette j))
  · intro m i j
    by_cases hij : i = j
    · subst j
      simp only [ClockedFiniteArray.entry_diag]
    · have hh := congrArg (fun z => z.2 m i j) harray
      change (if i = j then 0 else ClockedArrayReadback.entry p H m
        (samplePoint p H x c S N ω t i) (samplePoint p H x c S N ω t j)) =
        (if i = j then 0 else ClockedArrayReadback.entry p H m
        (samplePoint p H x c S N ω₀ t i) (samplePoint p H x c S N ω₀ t j)) at hh
      rw [ite_eq_right hij,ite_eq_right hij] at hh
      exact (entry_at p A H x c S N t phase₀ ω₀ f₀ e₀ he₀ hpalette₀ m i j).symm.trans
        (hh.symm.trans (entry_at p A H x c S N t phase ω f e he hpalette m i j))

end TuranUniversality.StructuralThree.ClockedSampledArrayAgreement
