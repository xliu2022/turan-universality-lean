module

public import TuranUniversality.StructuralThree.PhysicalSubcoreBounds

/-!
# Exact nonnegative remainder after retaining complete physical components

The selected matching pairs and complete time stars contribute literal
square summands.  The remainder consists exactly of all other pair or
center squares and the original unmatched squares.  Matching capacity
also proves that a selected endpoint cannot be joined to an exterior
endpoint.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalSubcoreRemainder

open scoped BigOperators
open Weighted

variable {I V : Type*} [Fintype I] [DecidableEq V]

def selectedPairs (f g : I → V) : Finset (V × V) := Finset.univ.image fun i => (f i, g i)

theorem selectedPairs_subset {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hp : ∀ i, (f i, g i) ∈ D.pairs) : selectedPairs f g ⊆ D.pairs := by
  rintro p hh
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
  exact hp i

def matchingRemainder {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (x : V → ℝ) : ℝ :=
  (∑ p ∈ D.pairs \ selectedPairs f g, (x p.1 - x p.2)^2) +
    (∑ a ∈ U \ D.leftMatched, (x a)^2) + (∑ b ∈ W \ D.rightMatched, (x b)^2)

theorem matchingRemainder_nonneg {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (x : V → ℝ) : 0 ≤ matchingRemainder D f g x := by
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem matching_defect_eq {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hf : Function.Injective f)
    (hp : ∀ i, (f i, g i) ∈ D.pairs) (x : V → ℝ) :
    D.defect x x = (∑ i, (x (f i) - x (g i))^2) + matchingRemainder D f g x := by
  have himg : (∑ p ∈ selectedPairs f g, (x p.1 - x p.2)^2) =
      ∑ i, (x (f i) - x (g i))^2 := by
    apply Finset.sum_image
    intro i _ j _ h
    exact hf (congrArg Prod.fst h)
  have hs := Finset.sum_sdiff (selectedPairs_subset D f g hp)
    (f := fun p => (x p.1 - x p.2)^2)
  rw [himg] at hs
  unfold PartialMatching.defect matchingRemainder
  linarith

omit [Fintype I] [DecidableEq V] in
/-- Selected complete matching components are closed under actual edges. -/
theorem matching_range_closed {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hp : ∀ i, (f i, g i) ∈ D.pairs)
    {a b : V} (hab : (a, b) ∈ D.pairs) :
    a ∈ Set.range f ↔ b ∈ Set.range g := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (congrArg Prod.snd (D.left_injective hab (hp i) rfl)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (congrArg Prod.fst (D.right_injective hab (hp i) rfl)).symm⟩

omit [Fintype I] in
theorem matching_unmatched_left {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hp : ∀ i, (f i, g i) ∈ D.pairs)
    {a : V} (ha : a ∈ U \ D.leftMatched) : a ∉ Set.range f := by
  rintro ⟨i, rfl⟩
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(f i, g i), hp i, rfl⟩)

omit [Fintype I] in
theorem matching_unmatched_right {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hp : ∀ i, (f i, g i) ∈ D.pairs)
    {a : V} (ha : a ∈ W \ D.rightMatched) : a ∉ Set.range g := by
  rintro ⟨i, rfl⟩
  exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(f i, g i), hp i, rfl⟩)

def timeResidual (T : TwoLeafTime.System V) (x : V → ℝ) (a : V) : ℝ :=
  (x a - T.TH.reverse.liftWeight x a - T.TB.reverse.liftWeight x a)^2

def timeRemainder (T : TwoLeafTime.System V) (f : I → V) (x : V → ℝ) : ℝ :=
  (∑ a ∈ T.X \ Finset.univ.image f, timeResidual T x a) +
    (∑ a ∈ T.H \ T.TH.rightMatched, (x a)^2) +
    (∑ a ∈ T.B \ T.TB.rightMatched, (x a)^2)

theorem timeRemainder_nonneg (T : TwoLeafTime.System V) (f : I → V) (x : V → ℝ) :
    0 ≤ timeRemainder T f x := by
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem time_defect_eq (T : TwoLeafTime.System V) (f g h : I → V)
    (hf : Function.Injective f) (hH : ∀ i, (f i, g i) ∈ T.TH.pairs)
    (hB : ∀ i, (f i, h i) ∈ T.TB.pairs) (x : V → ℝ) :
    T.toStarForest.defect x =
      (∑ i, (x (f i) - (x (g i) + x (h i)))^2) + timeRemainder T f x := by
  have hsub : Finset.univ.image f ⊆ T.X := by
    rintro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact T.TH.left_mem _ (hH i)
  have hres (i : I) : timeResidual T x (f i) = (x (f i) - (x (g i) + x (h i)))^2 := by
    unfold timeResidual
    rw [T.TH.reverse.liftWeight_of_pair x ((T.TH.mem_reverse _ _).mpr (hH i)),
      T.TB.reverse.liftWeight_of_pair x ((T.TB.mem_reverse _ _).mpr (hB i))]
    ring
  have himg : (∑ a ∈ Finset.univ.image f, timeResidual T x a) =
      ∑ i, (x (f i) - (x (g i) + x (h i)))^2 := by
    rw [Finset.sum_image (fun i _ j _ hh => hf hh)]
    exact Finset.sum_congr rfl fun i _ => hres i
  have hs := Finset.sum_sdiff hsub (f := timeResidual T x)
  rw [himg] at hs
  rw [T.toStarForest_defect]
  unfold TwoLeafTime.System.defect timeRemainder timeResidual at *
  linarith

end TuranUniversality.StructuralThree.PhysicalSubcoreRemainder
