module

public import TuranUniversality.StructuralThree.PhysicalSubcoreRemainder

@[expose] public section

/-! # Exact physical defect after deleting complete actual components

Deleting means setting the weights of the retained core vertices to zero
on the original carrier.  Complete matching pairs and complete two-leaf
stars are closed by the actual capacity axioms.  Their exterior defect is
exactly the nonnegative remainder, not merely bounded by the full defect.
-/

namespace TuranUniversality.StructuralThree.PhysicalSubcoreExterior

open Weighted PhysicalSubcoreRemainder
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {I V : Type*} [Fintype I] [DecidableEq V]

def outsideWeight (K : Finset V) (x : V → ℝ) (a : V) : ℝ :=
  if a ∈ K then 0 else x a

@[simp] theorem outsideWeight_of_mem (K : Finset V) (x : V → ℝ) {a : V} (ha : a ∈ K) :
    outsideWeight K x a = 0 := by simp [outsideWeight,ha]

@[simp] theorem outsideWeight_of_notMem (K : Finset V) (x : V → ℝ) {a : V} (ha : a ∉ K) :
    outsideWeight K x a = x a := by simp [outsideWeight,ha]

theorem outsideWeight_nonneg (K : Finset V) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∀ a, 0 ≤ outsideWeight K x a := by
  intro a
  unfold outsideWeight
  split_ifs <;> simp_all

theorem outsideWeight_le (K : Finset V) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∀ a, outsideWeight K x a ≤ x a := by
  intro a
  unfold outsideWeight
  split_ifs <;> simp_all

omit [Fintype I] in
theorem outsideWeight_sum_le [Fintype V] (K : Finset V) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) :
    ∑ a, outsideWeight K x a ≤ ∑ a, x a :=
  Finset.sum_le_sum (fun a _ => outsideWeight_le K x hx a)

variable {U W : Finset V} (D : PartialMatching U W) (f g : I → V)
  (hp : ∀ i, (f i,g i) ∈ D.pairs) (K : Finset V)
  (hleft : ∀ a ∈ U, a ∈ K ↔ a ∈ Set.range f)
  (hright : ∀ b ∈ W, b ∈ K ↔ b ∈ Set.range g)

include hp hleft hright in
omit [Fintype I] [DecidableEq V] in
/-- Every actual matched pair is entirely inside or entirely outside. -/
theorem matching_closed {a b : V} (hab : (a,b) ∈ D.pairs) : a ∈ K ↔ b ∈ K := by
  rw [hleft a (D.left_mem _ hab),hright b (D.right_mem _ hab)]
  exact matching_range_closed D f g hp hab

include hp hleft hright in
theorem pair_outside_of_not_selected {a b : V} (hab : (a,b) ∈ D.pairs)
    (hnot : (a,b) ∉ selectedPairs f g) : a ∉ K ∧ b ∉ K := by
  have hl : a ∉ K := by
    intro ha
    obtain ⟨i,hi⟩ := (hleft a (D.left_mem _ hab)).mp ha
    have he : (f i,g i) = (a,b) := D.left_injective (hp i) hab hi
    exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  exact ⟨hl,fun hb => hl ((matching_closed D f g hp K hleft hright hab).mpr hb)⟩

include hp hleft in
omit [Fintype I] in
theorem unmatched_left_outside {a : V} (ha : a ∈ U \ D.leftMatched) : a ∉ K := by
  intro hk
  exact matching_unmatched_left D f g hp ha ((hleft a (Finset.mem_sdiff.mp ha).1).mp hk)

include hp hright in
omit [Fintype I] in
theorem unmatched_right_outside {b : V} (hb : b ∈ W \ D.rightMatched) : b ∉ K := by
  intro hk
  exact matching_unmatched_right D f g hp hb ((hright b (Finset.mem_sdiff.mp hb).1).mp hk)

include hp hleft hright in
theorem matching_remainder_outside (x : V → ℝ) :
    matchingRemainder D f g (outsideWeight K x) = matchingRemainder D f g x := by
  unfold matchingRemainder
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hab
      obtain ⟨hab,hnot⟩ := Finset.mem_sdiff.mp hab
      obtain ⟨ha,hb⟩ := pair_outside_of_not_selected D f g hp K hleft hright hab hnot
      rw [outsideWeight_of_notMem K x ha,outsideWeight_of_notMem K x hb]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [outsideWeight_of_notMem K x (unmatched_left_outside D f g hp K hleft ha)]
  · apply Finset.sum_congr rfl
    intro b hb
    rw [outsideWeight_of_notMem K x (unmatched_right_outside D f g hp K hright hb)]

include hp hleft hright in
theorem matching_defect_eq_exterior (hf : Function.Injective f) (x : V → ℝ) :
    D.defect x x = (∑ i, (x (f i)-x (g i))^2) +
      D.defect (outsideWeight K x) (outsideWeight K x) := by
  have hz : (∑ i, (outsideWeight K x (f i)-outsideWeight K x (g i))^2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hfi : f i ∈ K := (hleft _ (D.left_mem _ (hp i))).mpr ⟨i,rfl⟩
    have hgi : g i ∈ K := (hright _ (D.right_mem _ (hp i))).mpr ⟨i,rfl⟩
    simp [hfi,hgi]
  rw [matching_defect_eq D f g hf hp (outsideWeight K x),hz,zero_add,
    matching_remainder_outside D f g hp K hleft hright]
  exact matching_defect_eq D f g hf hp x

include hp hleft hright in
omit [Fintype I] in
theorem reverse_liftWeight_outside (x : V → ℝ) (a : V) (ha : a ∉ K) :
    D.reverse.liftWeight (outsideWeight K x) a = D.reverse.liftWeight x a := by
  unfold PartialMatching.liftWeight
  apply Finset.sum_congr rfl
  rintro ⟨b,c⟩ hbc
  by_cases hc : c = a
  · subst c
    have hab : (a,b) ∈ D.pairs := (D.mem_reverse a b).mp hbc
    have hb : b ∉ K := fun hb => ha ((matching_closed D f g hp K hleft hright hab).mpr hb)
    simp [outsideWeight_of_notMem K x hb]
  · simp [hc]

section Time

variable (T : TwoLeafTime.System V) (f g h : I → V)
  (hH : ∀ i, (f i,g i) ∈ T.TH.pairs) (hB : ∀ i, (f i,h i) ∈ T.TB.pairs)
  (K : Finset V)
  (hcenter : ∀ a ∈ T.X, a ∈ K ↔ a ∈ Set.range f)
  (hfirst : ∀ a ∈ T.H, a ∈ K ↔ a ∈ Set.range g)
  (hsecond : ∀ a ∈ T.B, a ∈ K ↔ a ∈ Set.range h)

include hH hB hcenter hfirst hsecond in
theorem time_remainder_outside (x : V → ℝ) :
    timeRemainder T f (outsideWeight K x) = timeRemainder T f x := by
  unfold timeRemainder
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro a ha
      have haK : a ∉ K := by
        intro hk
        obtain ⟨i,hi⟩ := (hcenter a (Finset.mem_sdiff.mp ha).1).mp hk
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
      unfold timeResidual
      rw [outsideWeight_of_notMem K x haK,
        reverse_liftWeight_outside T.TH f g hH K hcenter hfirst x a haK,
        reverse_liftWeight_outside T.TB f h hB K hcenter hsecond x a haK]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [outsideWeight_of_notMem K x (unmatched_right_outside T.TH f g hH K hfirst ha)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [outsideWeight_of_notMem K x (unmatched_right_outside T.TB f h hB K hsecond ha)]

include hH hB hcenter hfirst hsecond in
theorem time_defect_eq_exterior (hf : Function.Injective f) (x : V → ℝ) :
    T.toStarForest.defect x = (∑ i, (x (f i)-(x (g i)+x (h i)))^2) +
      T.toStarForest.defect (outsideWeight K x) := by
  have hz : (∑ i, (outsideWeight K x (f i)-
      (outsideWeight K x (g i)+outsideWeight K x (h i)))^2) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hfi : f i ∈ K := (hcenter _ (T.TH.left_mem _ (hH i))).mpr ⟨i,rfl⟩
    have hgi : g i ∈ K := (hfirst _ (T.TH.right_mem _ (hH i))).mpr ⟨i,rfl⟩
    have hhi : h i ∈ K := (hsecond _ (T.TB.right_mem _ (hB i))).mpr ⟨i,rfl⟩
    simp [hfi,hgi,hhi]
  rw [time_defect_eq T f g h hf hH hB (outsideWeight K x),hz,zero_add,
    time_remainder_outside T f g h hH hB K hcenter hfirst hsecond]
  exact time_defect_eq T f g h hf hH hB x

end Time

end TuranUniversality.StructuralThree.PhysicalSubcoreExterior
