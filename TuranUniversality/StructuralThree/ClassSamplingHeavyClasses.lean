module

public import TuranUniversality.StructuralThree.ClassSamplingSupport
public import TuranUniversality.StructuralThree.IndependentSampleCoverage

/-! # Heavy points of a covered sample are exactly its heavy selected classes -/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingHeavyClasses

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {Label : Type v} [Fintype V] [DecidableEq V] [DecidableEq Label]
  (c : V → Label) (x : V → ℝ) (S : Finset Label) (N : ℕ)

def heavyClasses (t : ℝ) : Finset Label := S.filter fun j => t ≤ mass (cell c x j)

def selectedSlot (t : ℝ) (j : ↥(heavyClasses c x S t)) : Slot S N :=
  .inl ⟨j.val,(Finset.mem_filter.mp j.property).1⟩

omit [DecidableEq V] in
theorem residual_slot_mass (i : Fin N) :
    slotMass (vector c x S N) (.inr i) = mass (residual c x S) / (N : ℝ) := by
  simp only [slotMass,vector,mass,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,div_eq_mul_inv]
  ring

variable (hx : ∀ a,0 ≤ x a) (B : V → V → Prop) (hirr : ∀ a,¬ B a a)
  (ω : Slot S N → V) (hcover : IndependentSampleCoverage.Covered B (slotMass (vector c x S N)) ω)
  (t : ℝ) (ht : 0 < t)
  (hres : mass (residual c x S)/(N:ℝ) < t)

include hx hirr hcover ht hres in
theorem heavy_iff_selected (a : V) :
    t ≤ sampledWeights (slotMass (vector c x S N)) ω a ↔
      ∃ j : ↥(heavyClasses c x S t),ω (selectedSlot c x S N t j) = a := by
  have hm : ∀ i,0 ≤ slotMass (vector c x S N) i :=
    fun i => mass_nonneg _ (vector_nonneg c x hx S N i)
  constructor
  · intro ha
    obtain ⟨i,hi,hia⟩ := (IndependentSampleCoverage.sampled_positive_iff _ hm ω a).mp (ht.trans_le ha)
    have he := IndependentSampleCoverage.sampled_at_slot B hirr _ hm ω hcover i hi
    rw [hia] at he
    have hit : t ≤ slotMass (vector c x S N) i := he ▸ ha
    cases i with
    | inl j =>
      have hj : j.val ∈ heavyClasses c x S t := Finset.mem_filter.mpr ⟨j.property,hit⟩
      exact ⟨⟨j.val,hj⟩,hia⟩
    | inr i =>
      rw [residual_slot_mass] at hit
      exact (not_lt_of_ge hit hres).elim
  · rintro ⟨j,rfl⟩
    have hj : t ≤ slotMass (vector c x S N) (selectedSlot c x S N t j) :=
      (Finset.mem_filter.mp j.property).2
    rw [IndependentSampleCoverage.sampled_at_slot B hirr _ hm ω hcover _ (ht.trans_le hj)]
    exact hj

include hirr hcover ht in
def classEmbedding : ↥(heavyClasses c x S t) ↪ V where
  toFun j := ω (selectedSlot c x S N t j)
  inj' := by
    intro i j he
    have hi : 0 < slotMass (vector c x S N) (selectedSlot c x S N t i) :=
      ht.trans_le (Finset.mem_filter.mp i.property).2
    have hj : 0 < slotMass (vector c x S N) (selectedSlot c x S N t j) :=
      ht.trans_le (Finset.mem_filter.mp j.property).2
    have hs := IndependentSampleCoverage.injective_positive B hirr _ ω hcover _ _ hi hj he
    exact Subtype.ext (congrArg (fun s : ↥S => s.val) (Sum.inl.inj hs))

include hx hirr hcover ht hres in
theorem heavy_set_eq :
    (Finset.univ.filter fun a => t ≤ sampledWeights (slotMass (vector c x S N)) ω a) =
      Finset.univ.image (classEmbedding c x S N B hirr ω hcover t ht) := by
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    heavy_iff_selected c x S N hx B hirr ω hcover t ht hres,Finset.mem_image]
  simp only [classEmbedding,Function.Embedding.coeFn_mk]

section MatchingImages

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J]

omit [Fintype V] in
theorem exists_equiv_of_image_eq (f : I ↪ V) (g : J ↪ V)
    (h : Finset.univ.image f = Finset.univ.image g) :
    ∃ e : I ≃ J,∀ i,f i = g (e i) := by
  have hr : Set.range f = Set.range g := by
    ext v
    have hh := congrArg (fun K : Finset V => v ∈ K) h
    simpa only [Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using Iff.of_eq hh
  let e : I ≃ J := (Equiv.ofInjective f f.injective).trans
    ((Set.equivOfEq hr).trans (Equiv.ofInjective g g.injective).symm)
  refine ⟨e,?_⟩
  intro i
  have hh := Equiv.apply_ofInjective_symm g.injective
    ((Set.equivOfEq hr) ((Equiv.ofInjective f f.injective) i))
  exact hh.symm

end MatchingImages
end TuranUniversality.StructuralThree.ClassSamplingHeavyClasses
