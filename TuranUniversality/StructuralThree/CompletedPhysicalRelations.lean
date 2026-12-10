module

public import TuranUniversality.StructuralThree.TimeStars
public import TuranUniversality.Weighted.Matching

@[expose] public section

/-! # Actual complete copy matchings and two-leaf time stars

These constructors build the finite relations themselves. Their defect
formulas follow from complete incidence, rather than from an assumed
energy comparison.
-/

namespace TuranUniversality.StructuralThree.CompletedPhysicalRelations

open Weighted
open scoped BigOperators

universe u v
variable {I : Type u} {V : Type v} [Fintype I] [DecidableEq I] [DecidableEq V]

def image (f : I → V) : Finset V := Finset.univ.image f

def matching (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g) :
    PartialMatching (image f) (image g) where
  pairs := Finset.univ.image fun i => (f i, g i)
  left_mem := by
    rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  right_mem := by
    rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  left_injective := by
    rintro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg (fun k => (f k, g k)) (hf h)
  right_injective := by
    rintro p hp q hq h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg (fun k => (f k, g k)) (hg h)

omit [DecidableEq I] in
theorem matching_left (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g) :
    (matching f g hf hg).leftMatched = image f := by
  simp [matching, PartialMatching.leftMatched, image, Finset.image_image, Function.comp_def]

omit [DecidableEq I] in
theorem matching_right (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g) :
    (matching f g hf hg).rightMatched = image g := by
  simp [matching, PartialMatching.rightMatched, image, Finset.image_image, Function.comp_def]

omit [DecidableEq I] in
theorem matching_defect (f g : I → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (x : V → ℝ) :
    (matching f g hf hg).defect x x = ∑ i, (x (f i) - x (g i)) ^ 2 := by
  rw [PartialMatching.defect, matching_left, matching_right]
  simp only [Finset.sdiff_self, Finset.sum_empty, add_zero]
  apply Finset.sum_image
  intro i _ j _ h
  exact hf (congrArg Prod.fst h)

def singletonPartition (f : I → V) (hf : Function.Injective f) :
    TypePartition (image f) I where
  block := fun i => {f i}
  disjoint := by
    intro i _ j _ hij
    simp only [Finset.disjoint_singleton_left, Finset.mem_singleton]
    exact fun h => hij (hf h)
  cover := by ext v; simp [image, eq_comm]

def pairPartition (g h : I → V) (hg : Function.Injective g) (hh : Function.Injective h)
    (hgh : ∀ i j, g i ≠ h j) : TypePartition (image g ∪ image h) I where
  block := fun i => {g i, h i}
  disjoint := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with hw | hw
    · exact hij (hg hw)
    · exact hgh i j hw
    · exact hgh j i hw.symm
    · exact hij (hh hw)
  cover := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, image, Finset.mem_image]
    aesop

def timeStars (f g h : I → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j) :
    StarForest (image f) (image g ∪ image h) I where
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hw
      exact hfg i j he.symm
    · obtain ⟨j, _, he⟩ := Finset.mem_image.mp hw
      exact hfh i j he.symm
  centers := singletonPartition f hf
  leaves := pairPartition g h hg hh hgh
  center_card := by intro i; simp [singletonPartition]
  centerless_leaf_card := by intro i hi; simp [singletonPartition] at hi

omit [DecidableEq I] in
theorem timeStars_defect (f g h : I → V)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ i j, f i ≠ g j) (hfh : ∀ i j, f i ≠ h j) (hgh : ∀ i j, g i ≠ h j)
    (x : V → ℝ) :
    (timeStars f g h hf hg hh hfg hfh hgh).defect x =
      ∑ i, (x (f i) - (x (g i) + x (h i))) ^ 2 := by
  simp [StarForest.defect, timeStars, TypePartition.mass, singletonPartition,
    pairPartition, hgh]

end TuranUniversality.StructuralThree.CompletedPhysicalRelations
