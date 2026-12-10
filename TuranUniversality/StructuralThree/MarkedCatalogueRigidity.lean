module

public import TuranUniversality.StructuralThree.MarkedChordRigidity

@[expose] public section

/-! # The actual marked code catalogue is rigid

A root permutation taking only the first three code complements into
the catalogue already fixes all roots. Four-cycle detection identifies
the first unordered pair; actual cyclic distance identifies the third
matching; the three actual chord centers then force the identity.
-/

namespace TuranUniversality.StructuralThree.MarkedCatalogueRigidity

open Weighted Construction PerfectPairingCompletion AlternatingFourCycleCompletion
open AlternatingCyclePairings AlternatingCycleHamiltonian MarkedCyclePairings
open CycleChordSemantics MarkedMatchingCatalogue MarkedChordRigidity

theorem first_pair_indices {n e r : ℕ} [NeZero n] {he : e+5<n}
    (C : Catalogue n e r he) (hn : 2<n) (f : Roots n ≃ Roots n)
    (i j : Fin (r+3))
    (h₀ : PerfectPairing.Maps f (first n) (C.matching i))
    (h₁ : PerfectPairing.Maps f (second n) (C.matching j)) :
    (i.val=0 ∧ j.val=1) ∨ (i.val=1 ∧ j.val=0) := by
  have hij : i≠j := by
    intro h
    subst j
    exact PerfectPairing.Maps.not_same_target (cyclic_pair n hn).1
      ((first n).has_pair ⟨Sum.inl 0,Finset.mem_univ _⟩) h₀ h₁
  have hno : ¬ AlternatingFourCycle (C.matching i) (C.matching j) := by
    intro h
    exact (cyclic_pair n hn).2 ((alternatingFourCycle_iff f h₀ h₁).mpr h)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rcases C.squares i j hlt with h | h
    · exact Or.inl h
    · exact False.elim (hno h)
  · rcases C.squares j i hlt with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact False.elim (hno h.symm)

theorem cycle_map {n e r : ℕ} [NeZero n] {he : e+5<n}
    (C : Catalogue n e r he) (hn : 2<n) (f : Roots n ≃ Roots n)
    (i j : Fin (r+3))
    (h₀ : PerfectPairing.Maps f (first n) (C.matching i))
    (h₁ : PerfectPairing.Maps f (second n) (C.matching j)) :
    ∀ a b, (cycleUnion n).Adj a b ↔ (cycleUnion n).Adj (f a) (f b) := by
  rcases first_pair_indices C hn f i j h₀ h₁ with h | h
  · have hi : i=⟨0,by omega⟩ := Fin.ext h.1
    have hj : j=⟨1,by omega⟩ := Fin.ext h.2
    rw [hi,C.first_eq] at h₀
    rw [hj,C.second_eq] at h₁
    intro a b
    exact or_congr (h₀ a b) (h₁ a b)
  · have hi : i=⟨1,by omega⟩ := Fin.ext h.1
    have hj : j=⟨0,by omega⟩ := Fin.ext h.2
    rw [hi,C.second_eq] at h₀
    rw [hj,C.first_eq] at h₁
    intro a b
    exact (or_congr (h₀ a b) (h₁ a b)).trans or_comm

theorem distanceTwo_map (n : ℕ) [NeZero n] (f : Roots n ≃ Roots n)
    (hcycle : ∀ a b, (cycleUnion n).Adj a b → (cycleUnion n).Adj (f a) (f b))
    {a b : Roots n} (hab : (distanceTwo n).Adj a b) :
    (distanceTwo n).Adj (f a) (f b) := by
  obtain ⟨hne,c,hac,hcb⟩ := (distanceTwo_iff n a b).mp hab
  exact (distanceTwo_iff n (f a) (f b)).mpr
    ⟨fun h => hne (f.injective h),f c,hcycle _ _ hac,hcycle _ _ hcb⟩

/-- The source and target block may have different marker parameters.
The three matching images identify that parameter and every root. -/
theorem rigid_of_matching_images {n e e' r r' : ℕ} [NeZero n]
    {hbase : e+5<n} {hbase' : e'+5<n}
    (C : Catalogue n e r hbase) (D : Catalogue n e' r' hbase')
    (he : 8+2*e<n) (he' : 8+2*e'<n)
    (f : Roots n ≃ Roots n) (i₀ i₁ i₂ : Fin (r'+3))
    (h₀ : PerfectPairing.Maps f (C.matching ⟨0,by omega⟩) (D.matching i₀))
    (h₁ : PerfectPairing.Maps f (C.matching ⟨1,by omega⟩) (D.matching i₁))
    (h₂ : PerfectPairing.Maps f (C.matching ⟨2,by omega⟩) (D.matching i₂)) :
    (∀ a, f a=a) ∧ e=e' := by
  have hn : 2<n := by omega
  rw [C.first_eq] at h₀
  rw [C.second_eq] at h₁
  have hcycle := cycle_map D hn f i₀ i₁ h₀ h₁
  have hforward := fun a b => (hcycle a b).mp
  have hi₂ : i₂.val=2 := by
    let p : Finset (Roots n) := {Sum.inl ⟨0,by omega⟩,Sum.inl ⟨1,by omega⟩}
    have hpMark : p ∈ markerPairs n e hbase := by simp [p,markerPairs]
    have hp := C.contains_marks hpMark
    obtain ⟨a,ha,b,hb,hD⟩ := (C.exactly_marks p hp).mpr hpMark
    have hp' := h₂.image_mem hp
    by_contra hnot
    exact D.unmarked i₂ hnot (p.image f) hp' (f a)
      (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (f b) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
      (distanceTwo_map n f hforward hD)
  have hi₂eq : i₂=⟨2,by omega⟩ := Fin.ext hi₂
  rw [hi₂eq] at h₂
  apply rigid_of_chord_images n e e' he he' f hforward
  intro p hpMark
  have hp := C.contains_marks hpMark
  obtain ⟨a,ha,b,hb,hD⟩ := (C.exactly_marks p hp).mpr hpMark
  exact (D.exactly_marks (p.image f) (h₂.image_mem hp)).mp
    ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,f b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,
      distanceTwo_map n f hforward hD⟩

theorem rigid_of_code_images {n e e' r r' : ℕ} [NeZero n]
    {hbase : e+5<n} {hbase' : e'+5<n}
    (C : Catalogue n e r hbase) (D : Catalogue n e' r' hbase')
    (he : 8+2*e<n) (he' : 8+2*e'<n)
    (f : Roots n ≃ Roots n) (i₀ i₁ i₂ : Fin (r'+3))
    (h₀ : (C.matching ⟨0,by omega⟩).code.image (fun p => p.image f)=(D.matching i₀).code)
    (h₁ : (C.matching ⟨1,by omega⟩).code.image (fun p => p.image f)=(D.matching i₁).code)
    (h₂ : (C.matching ⟨2,by omega⟩).code.image (fun p => p.image f)=(D.matching i₂).code) :
    (∀ a, f a=a) ∧ e=e' :=
  rigid_of_matching_images C D he he' f i₀ i₁ i₂
    (PerfectPairing.Maps.of_code_image h₀) (PerfectPairing.Maps.of_code_image h₁)
    (PerfectPairing.Maps.of_code_image h₂)

def Rigid {n e r : ℕ} [NeZero n] {he : e+5<n} (C : Catalogue n e r he) : Prop :=
  ∀ f : Roots n ≃ Roots n,
    (∃ i, (C.matching ⟨0,by omega⟩).code.image (fun p => p.image f)=(C.matching i).code) →
    (∃ i, (C.matching ⟨1,by omega⟩).code.image (fun p => p.image f)=(C.matching i).code) →
    (∃ i, (C.matching ⟨2,by omega⟩).code.image (fun p => p.image f)=(C.matching i).code) →
    f=Equiv.refl _

/-- The marked code catalogue and its rigidity are constructed together
from explicit numerical bounds. -/
theorem exists_rigid_catalogue (n e r : ℕ) [NeZero n]
    (he : 8+2*e<n) (hsize : 16*(r+3)+64≤2*n) :
    ∃ C : Catalogue n e r (by omega), Rigid C := by
  obtain ⟨C⟩ := exists_catalogue n e r (by omega) hsize
  refine ⟨C,?_⟩
  intro f h₀ h₁ h₂
  obtain ⟨i₀,h₀⟩ := h₀
  obtain ⟨i₁,h₁⟩ := h₁
  obtain ⟨i₂,h₂⟩ := h₂
  have hfix := (rigid_of_code_images C C he he f i₀ i₁ i₂ h₀ h₁ h₂).1
  exact Equiv.ext hfix

end TuranUniversality.StructuralThree.MarkedCatalogueRigidity
