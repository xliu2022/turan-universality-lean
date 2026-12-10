module

public import TuranUniversality.StructuralThree.CompletedPhysicalRelations
public import TuranUniversality.StructuralThree.TwoLeafTimeStars

/-!
# Actual complete subrelations contribute their own physical defects

Every matched-pair square and every complete two-leaf center square is a
literal summand of the observed defect.  Injective complete subrelations
therefore have at most the original physical defect, for arbitrary signed
weights.  Missing incidences and exterior components contribute only
nonnegative remaining squares.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalSubcoreBounds

open scoped BigOperators
open Weighted

variable {I V : Type*} [Fintype I] [DecidableEq V]

theorem matching_squares_le {U W : Finset V} (D : PartialMatching U W)
    (f g : I → V) (hf : Function.Injective f)
    (hp : ∀ i, (f i, g i) ∈ D.pairs) (x : V → ℝ) :
    (∑ i, (x (f i) - x (g i)) ^ 2) ≤ D.defect x x := by
  have hsub : (Finset.univ.image fun i => (f i, g i)) ⊆ D.pairs := by
    rintro p hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    exact hp i
  have himg : (∑ p ∈ Finset.univ.image (fun i => (f i, g i)), (x p.1 - x p.2)^2) =
      ∑ i, (x (f i) - x (g i))^2 := by
    apply Finset.sum_image
    intro i _ j _ h
    exact hf (congrArg Prod.fst h)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg (x p.1 - x p.2))
  rw [himg] at hs
  have hl : 0 ≤ ∑ a ∈ U \ D.leftMatched, (x a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ W \ D.rightMatched, (x b)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold PartialMatching.defect
  linarith

/-- A complete selected star retains both actual leaves of its center. -/
theorem time_squares_le (T : TwoLeafTime.System V) (f g h : I → V)
    (hf : Function.Injective f) (hH : ∀ i, (f i, g i) ∈ T.TH.pairs)
    (hB : ∀ i, (f i, h i) ∈ T.TB.pairs) (x : V → ℝ) :
    (∑ i, (x (f i) - (x (g i) + x (h i)))^2) ≤ T.toStarForest.defect x := by
  let residual := fun c => (x c - T.TH.reverse.liftWeight x c - T.TB.reverse.liftWeight x c)^2
  have hsub : Finset.univ.image f ⊆ T.X := by
    rintro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact T.TH.left_mem _ (hH i)
  have hres (i : I) : residual (f i) = (x (f i) - (x (g i) + x (h i)))^2 := by
    dsimp [residual]
    rw [T.TH.reverse.liftWeight_of_pair x ((T.TH.mem_reverse _ _).mpr (hH i)),
      T.TB.reverse.liftWeight_of_pair x ((T.TB.mem_reverse _ _).mpr (hB i))]
    ring
  have himg : (∑ c ∈ Finset.univ.image f, residual c) =
      ∑ i, (x (f i) - (x (g i) + x (h i)))^2 := by
    rw [Finset.sum_image (fun i _ j _ hh => hf hh)]
    exact Finset.sum_congr rfl (fun i _ => hres i)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun c _ _ => (show 0 ≤ residual c from sq_nonneg _))
  rw [himg] at hs
  rw [T.toStarForest_defect]
  unfold TwoLeafTime.System.defect
  have hh : 0 ≤ ∑ a ∈ T.H \ T.TH.rightMatched, (x a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ a ∈ T.B \ T.TB.rightMatched, (x a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp [residual] at hs
  linarith

end TuranUniversality.StructuralThree.PhysicalSubcoreBounds
