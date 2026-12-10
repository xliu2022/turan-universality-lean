module

public import TuranUniversality.StructuralThree.WeightedRelationSums

@[expose] public section

/-! # The two weighted clustering steps

A low-degree vertex is isolated. Otherwise the full neighborhood of a
pivot is placed in one class. The latter edit cost is bounded by the sum
of the three possible orientations of a bad triple through that pivot.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.WeightedClusterSteps

open scoped BigOperators Classical
open WeightedRelationSums

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u
variable {V : Type u}

def assign (C : Finset V) (p : V) (c : V → V) (a : V) : V :=
  if a ∈ C then p else c a

theorem assign_maps {S C : Finset V} (hCS : C ⊆ S) {p : V} (hp : p ∈ C)
    (c : V → V) (hc : ∀ a ∈ S \ C,c a ∈ S \ C) :
    ∀ a ∈ S,assign C p c a ∈ S := by
  intro a ha
  by_cases h : a ∈ C
  · simpa only [assign,ite_eq_left h] using hCS hp
  · have hr : a ∈ S \ C := Finset.mem_sdiff.mpr ⟨ha,h⟩
    simpa only [assign,ite_eq_right h] using (Finset.mem_sdiff.mp (hc a hr)).1

theorem avoids_center {S C : Finset V} {p : V} (hp : p ∈ C)
    (c : V → V) (hc : ∀ a ∈ S \ C,c a ∈ S \ C) {a : V} (ha : a ∈ S \ C) :
    c a ≠ p := by
  intro h
  have hn := (Finset.mem_sdiff.mp (hc a ha)).2
  exact hn (h ▸ hp)

theorem mass_split {S C : Finset V} (hCS : C ⊆ S) (x : V → ℝ) :
    mass (S \ C) x + mass C x = mass S x := by
  have hd : Disjoint (S \ C) C :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 hb
  unfold mass
  rw [← Finset.sum_union hd,Finset.sdiff_union_of_subset hCS]

theorem pivot_pointwise (S : Finset V) (R : V → V → Prop)
    (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (p : V) (hp : p ∈ S) (c : V → V)
    (hc : ∀ a ∈ S \ neighbors S R p,c a ∈ S \ neighbors S R p)
    (a b : V) (ha : a ∈ S) (hb : b ∈ S) :
    disagreement R (assign (neighbors S R p) p c) a b ≤
      (if a ∈ S \ neighbors S R p ∧ b ∈ S \ neighbors S R p then
        disagreement R c a b else 0) +
        (bad R p a b + bad R a p b + bad R b p a) := by
  have hpC : p ∈ neighbors S R p := Finset.mem_filter.mpr ⟨hp,href p⟩
  have hap : R a p ↔ R p a := ⟨hsymm a p,hsymm p a⟩
  have hbp : R b p ↔ R p b := ⟨hsymm b p,hsymm p b⟩
  by_cases hpa : R p a <;> by_cases hpb : R p b
  · simp only [disagreement,assign,neighbors,Finset.mem_filter,ha,hb,hpa,hpb,
      true_and,ite_true,Finset.mem_sdiff,not_true_eq_false,and_false,
      ite_false,bad,hap,hbp]
    by_cases hab : R a b <;> simp [hab]
  · have hbn : c b ≠ p := avoids_center hpC c hc
      (Finset.mem_sdiff.mpr ⟨hb,by simpa only [neighbors,Finset.mem_filter,hb,true_and] using hpb⟩)
    simp only [disagreement,assign,neighbors,Finset.mem_filter,ha,hb,hpa,hpb,
      true_and,ite_true,ite_false,Finset.mem_sdiff,not_true_eq_false,
      not_false_eq_true,and_false,false_and,bad,hap,hbp,Ne.symm hbn]
    by_cases hab : R a b <;> simp [hab]
  · have han : c a ≠ p := avoids_center hpC c hc
      (Finset.mem_sdiff.mpr ⟨ha,by simpa only [neighbors,Finset.mem_filter,ha,true_and] using hpa⟩)
    simp only [disagreement,assign,neighbors,Finset.mem_filter,ha,hb,hpa,hpb,
      true_and,ite_true,ite_false,Finset.mem_sdiff,not_true_eq_false,
      not_false_eq_true,and_false,false_and,bad,hap,hbp,han]
    by_cases hab : R a b
    · have hba := hsymm a b hab
      simp [hab,hba]
    · have hba : ¬ R b a := fun h => hab (hsymm b a h)
      simp [hab,hba]
  · simp only [disagreement,assign,neighbors,Finset.mem_filter,ha,hb,hpa,hpb,
      true_and,ite_false,Finset.mem_sdiff,not_false_eq_true,and_self,ite_true,
      bad,hap,hbp,false_and,add_zero,le_refl]

theorem pivot_edit_le (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (p : V) (hp : p ∈ S) (c : V → V)
    (hc : ∀ a ∈ S \ neighbors S R p,c a ∈ S \ neighbors S R p) :
    edit S x R (assign (neighbors S R p) p c) ≤
      edit (S \ neighbors S R p) x R c + pivotError S x R p := by
  calc
    _ ≤ pairSum S x (fun a b =>
        (if a ∈ S \ neighbors S R p ∧ b ∈ S \ neighbors S R p then disagreement R c a b else 0) +
          (bad R p a b + bad R a p b + bad R b p a)) :=
      pairSum_mono S x hx (fun a ha b hb => pivot_pointwise S R href hsymm p hp c hc a b ha hb)
    _ = _ := by rw [pairSum_add,pairSum_mask Finset.sdiff_subset]; rfl

def starError (R : V → V → Prop) (p a b : V) : ℝ :=
  (if a = p then if R p b then 1 else 0 else 0) +
    (if b = p then if R p a then 1 else 0 else 0)

theorem isolate_pointwise (S : Finset V) (R : V → V → Prop)
    (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (p : V) (c : V → V)
    (hc : ∀ a ∈ S \ {p},c a ∈ S \ {p})
    (a b : V) (ha : a ∈ S) (hb : b ∈ S) :
    disagreement R (assign {p} p c) a b ≤
      (if a ∈ S \ {p} ∧ b ∈ S \ {p} then disagreement R c a b else 0) +
        starError R p a b := by
  by_cases hap : a = p <;> by_cases hbp : b = p
  · subst a
    subst b
    simp [disagreement,assign,starError,href]
  · subst a
    have hbn : c b ≠ p := avoids_center (Finset.mem_singleton_self p) c hc
      (Finset.mem_sdiff.mpr ⟨hb,by simpa using hbp⟩)
    simp only [disagreement,assign,Finset.mem_singleton,hbp,ite_false,ite_true,
      Finset.mem_sdiff,ha,hb,Ne.symm hbn,not_true_eq_false,and_false,
      false_and,starError]
    by_cases hR : R p b <;> simp [hR]
  · subst b
    have han : c a ≠ p := avoids_center (Finset.mem_singleton_self p) c hc
      (Finset.mem_sdiff.mpr ⟨ha,by simpa using hap⟩)
    have hR : R a p ↔ R p a := ⟨hsymm a p,hsymm p a⟩
    simp only [disagreement,assign,Finset.mem_singleton,hap,ite_false,ite_true,
      Finset.mem_sdiff,ha,hb,han,not_true_eq_false,and_false,starError,hR]
    by_cases hR : R p a <;> simp [hR]
  · simp only [disagreement,assign,Finset.mem_singleton,hap,hbp,ite_false,
      Finset.mem_sdiff,ha,hb,not_false_eq_true,and_self,ite_true,
      starError,add_zero,le_refl]

theorem pairSum_swap (S : Finset V) (x : V → ℝ) (f : V → V → ℝ) :
    pairSum S x (fun a b => f b a) = pairSum S x f := by
  unfold pairSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem starError_sum (S : Finset V) (x : V → ℝ) (R : V → V → Prop)
    (p : V) (hp : p ∈ S) : pairSum S x (starError R p) = 2 * x p * degree S x R p := by
  have h : pairSum S x (fun a b => if a = p then if R p b then (1 : ℝ) else 0 else 0) =
      x p * degree S x R p := by
    unfold pairSum
    rw [Finset.sum_eq_single p]
    · simp only [ite_true,mul_ite,mul_one,mul_zero]
      unfold degree mass neighbors
      rw [Finset.mul_sum]
      symm
      rw [Finset.sum_filter]
    · intro a _ hap
      simp only [ite_eq_right hap,mul_zero,Finset.sum_const_zero]
    · exact fun hn => (hn hp).elim
  unfold starError
  rw [pairSum_add,pairSum_swap S x
    (fun a b => if a = p then if R p b then (1 : ℝ) else 0 else 0),h]
  ring

theorem isolate_edit_le (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (p : V) (hp : p ∈ S) (c : V → V)
    (hc : ∀ a ∈ S \ {p},c a ∈ S \ {p}) :
    edit S x R (assign {p} p c) ≤ edit (S \ {p}) x R c + 2 * x p * degree S x R p := by
  calc
    _ ≤ pairSum S x (fun a b =>
        (if a ∈ S \ {p} ∧ b ∈ S \ {p} then disagreement R c a b else 0) + starError R p a b) :=
      pairSum_mono S x hx (fun a ha b hb => isolate_pointwise S R href hsymm p c hc a b ha hb)
    _ = _ := by rw [pairSum_add,pairSum_mask Finset.sdiff_subset,starError_sum S x R p hp]; rfl

end TuranUniversality.StructuralThree.WeightedClusterSteps
