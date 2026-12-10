module

public import TuranUniversality.StructuralThree.PhaseRelations

@[expose] public section

/-! # Actual composition and restriction of finite partial matchings

The composite is defined by the existence of an actual common middle
vertex. Its quadratic defect is bounded by twice the two original defects.
Restrictions preserve this bound when they are unions of actual matching
components, so no new missing incidence is introduced by a restriction.
-/

namespace TuranUniversality.Weighted.PartialMatching

open scoped BigOperators

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {U : Finset A} {V : Finset B} {W : Finset C}

set_option backward.isDefEq.respectTransparency false

/-- Extend the left weights to the actual matched vertices on the right,
using zero at an unmatched right vertex. -/
def liftWeight (P : PartialMatching U V) (x : A → ℝ) (b : B) : ℝ :=
  ∑ p ∈ P.pairs, if p.2 = b then x p.1 else 0

omit [DecidableEq A] [DecidableEq C] in
theorem liftWeight_of_pair (P : PartialMatching U V) (x : A → ℝ)
    {a : A} {b : B} (hab : (a, b) ∈ P.pairs) : P.liftWeight x b = x a := by
  unfold liftWeight
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro p hp hne
    have hpb : p.2 ≠ b := fun h => hne (P.right_injective hp hab h)
    simp [hpb]
  · exact fun h => (h hab).elim

omit [DecidableEq A] [DecidableEq C] in
theorem liftWeight_eq_zero (P : PartialMatching U V) (x : A → ℝ) (b : B)
    (h : ¬ ∃ a, (a, b) ∈ P.pairs) : P.liftWeight x b = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hpb : p.2 ≠ b := by
    intro heq
    exact h ⟨p.1, by simpa only [← heq] using hp⟩
  simp [hpb]

omit [DecidableEq A] [DecidableEq C] in
theorem sum_liftWeight_mul (P : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    (∑ b ∈ V, P.liftWeight x b * y b) = P.weight x y := by
  unfold liftWeight weight
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simpa only [eq_comm] using
    (Finset.sum_ite_eq' V p.2 (fun b => x p.1 * y b)).trans
      (by simp [P.right_mem p hp])

omit [DecidableEq C] in
theorem sum_liftWeight_sq_le (P : PartialMatching U V) (x : A → ℝ) :
    (∑ b ∈ V, (P.liftWeight x b) ^ 2) ≤ ∑ a ∈ U, (x a) ^ 2 := by
  have hzero (b : B) (_hb : b ∈ V) (hnot : b ∉ P.rightMatched) :
      (P.liftWeight x b) ^ 2 = 0 := by
    rw [P.liftWeight_eq_zero x b]
    · simp
    · rintro ⟨a, ha⟩
      exact hnot (Finset.mem_image.mpr ⟨(a, b), ha, rfl⟩)
  calc
    (∑ b ∈ V, (P.liftWeight x b) ^ 2) =
        ∑ b ∈ P.rightMatched, (P.liftWeight x b) ^ 2 :=
      (Finset.sum_subset P.rightMatched_subset hzero).symm
    _ = ∑ p ∈ P.pairs, (x p.1) ^ 2 := by
      rw [P.sum_rightMatched]
      exact Finset.sum_congr rfl fun p hp => by rw [P.liftWeight_of_pair x hp]
    _ = ∑ a ∈ P.leftMatched, (x a) ^ 2 := (P.sum_leftMatched (fun a => (x a) ^ 2)).symm
    _ ≤ ∑ a ∈ U, (x a) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
      P.leftMatched_subset (fun _ _ _ => sq_nonneg _)

/-- Relational composition through a common actual middle vertex. -/
def compose (P : PartialMatching U V) (Q : PartialMatching W V) : PartialMatching U W where
  pairs := (U ×ˢ W).filter fun p => ∃ b ∈ V, (p.1, b) ∈ P.pairs ∧ (p.2, b) ∈ Q.pairs
  left_mem := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  right_mem := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  left_injective := by
    intro p hp q hq heq
    obtain ⟨b, _, hpb, hqb⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨c, _, hpc, hqc⟩ := (Finset.mem_filter.mp hq).2
    have hbc : b = c := congrArg Prod.snd (P.left_injective hpb hpc heq)
    have hright : p.2 = q.2 := congrArg Prod.fst (Q.right_injective hqb hqc hbc)
    exact Prod.ext heq hright
  right_injective := by
    intro p hp q hq heq
    obtain ⟨b, _, hpb, hqb⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨c, _, hpc, hqc⟩ := (Finset.mem_filter.mp hq).2
    have hbc : b = c := congrArg Prod.snd (Q.left_injective hqb hqc heq)
    have hleft : p.1 = q.1 := congrArg (fun t : A × B => t.1) (P.right_injective hpb hpc hbc)
    exact Prod.ext hleft heq

@[simp] theorem mem_compose (P : PartialMatching U V) (Q : PartialMatching W V)
    (a : A) (c : C) :
    (a, c) ∈ (P.compose Q).pairs ↔ ∃ b, (a, b) ∈ P.pairs ∧ (c, b) ∈ Q.pairs := by
  constructor
  · intro h
    obtain ⟨b, _, hp, hq⟩ := (Finset.mem_filter.mp h).2
    exact ⟨b, hp, hq⟩
  · rintro ⟨b, hp, hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨P.left_mem _ hp, Q.left_mem _ hq⟩,
      ⟨b, P.right_mem _ hp, hp, hq⟩⟩

theorem compose_liftWeight_reverse (P : PartialMatching U V) (Q : PartialMatching W V)
    (z : C → ℝ) (a : A) :
    (P.compose Q).reverse.liftWeight z a = P.reverse.liftWeight (Q.liftWeight z) a := by
  by_cases hP : ∃ b, (a, b) ∈ P.pairs
  · obtain ⟨b, hab⟩ := hP
    rw [P.reverse.liftWeight_of_pair _ ((P.mem_reverse a b).mpr hab)]
    by_cases hQ : ∃ c, (c, b) ∈ Q.pairs
    · obtain ⟨c, hcb⟩ := hQ
      rw [Q.liftWeight_of_pair z hcb]
      exact (P.compose Q).reverse.liftWeight_of_pair z
        (((P.compose Q).mem_reverse a c).mpr ((P.mem_compose Q a c).mpr ⟨b, hab, hcb⟩))
    · rw [Q.liftWeight_eq_zero z b hQ]
      apply liftWeight_eq_zero
      rintro ⟨c, hc⟩
      obtain ⟨d, had, hcd⟩ := (P.mem_compose Q a c).mp
        (((P.compose Q).mem_reverse a c).mp hc)
      have hdb : d = b := congrArg Prod.snd (P.left_injective had hab rfl)
      exact hQ ⟨c, hdb ▸ hcd⟩
  · rw [P.reverse.liftWeight_eq_zero _ a (by simpa only [mem_reverse] using hP)]
    apply liftWeight_eq_zero
    rintro ⟨c, hc⟩
    obtain ⟨b, hab, _⟩ := (P.mem_compose Q a c).mp
      (((P.compose Q).mem_reverse a c).mp hc)
    exact hP ⟨b, hab⟩

/-- The composite bilinear weight is the scalar product of the two
actual weight vectors transferred to the common middle domain. -/
theorem compose_weight (P : PartialMatching U V) (Q : PartialMatching W V)
    (x : A → ℝ) (z : C → ℝ) :
    (P.compose Q).weight x z = ∑ b ∈ V, P.liftWeight x b * Q.liftWeight z b := by
  calc
    (P.compose Q).weight x z = (P.compose Q).reverse.weight z x :=
      ((P.compose Q).reverse_weight x z).symm
    _ = ∑ a ∈ U, (P.compose Q).reverse.liftWeight z a * x a :=
      ((P.compose Q).reverse.sum_liftWeight_mul z x).symm
    _ = ∑ a ∈ U, P.reverse.liftWeight (Q.liftWeight z) a * x a :=
      Finset.sum_congr rfl fun a _ => by rw [compose_liftWeight_reverse]
    _ = P.reverse.weight (Q.liftWeight z) x := P.reverse.sum_liftWeight_mul _ _
    _ = P.weight x (Q.liftWeight z) := P.reverse_weight _ _
    _ = ∑ b ∈ V, P.liftWeight x b * Q.liftWeight z b :=
      (P.sum_liftWeight_mul x (Q.liftWeight z)).symm

/-- The actual composite defect, including its unmatched endpoints, is
bounded by twice the physical defects of the two original matchings. -/
theorem compose_defect_le (P : PartialMatching U V) (Q : PartialMatching W V)
    (x : A → ℝ) (y : B → ℝ) (z : C → ℝ) :
    (P.compose Q).defect x z ≤ 2 * (P.defect x y + Q.defect z y) := by
  have hP := P.sum_liftWeight_sq_le x
  have hQ := Q.sum_liftWeight_sq_le z
  have hn : 0 ≤ ∑ b ∈ V, (P.liftWeight x b + Q.liftWeight z b - 2 * y b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ b ∈ V, (P.liftWeight x b + Q.liftWeight z b - 2 * y b) ^ 2) =
      (∑ b ∈ V, (P.liftWeight x b) ^ 2) + (∑ b ∈ V, (Q.liftWeight z b) ^ 2) +
      4 * (∑ b ∈ V, (y b) ^ 2) + 2 * (∑ b ∈ V, P.liftWeight x b * Q.liftWeight z b) -
      4 * P.weight x y - 4 * Q.weight z y := by
    rw [← P.sum_liftWeight_mul x y, ← Q.sum_liftWeight_mul z y]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he] at hn
  rw [(P.compose Q).defect_identity, P.defect_identity, Q.defect_identity, P.compose_weight]
  linarith

/-- Keep exactly the actual pairs whose endpoints are in the selected
left and right domains. -/
def restrict (P : PartialMatching U V) (U₀ : Finset A) (V₀ : Finset B) :
    PartialMatching U₀ V₀ where
  pairs := P.pairs.filter fun p => p.1 ∈ U₀ ∧ p.2 ∈ V₀
  left_mem := fun _ hp => (Finset.mem_filter.mp hp).2.1
  right_mem := fun _ hp => (Finset.mem_filter.mp hp).2.2
  left_injective := fun _ hp _ hq heq =>
    P.left_injective (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq
  right_injective := fun _ hp _ hq heq =>
    P.right_injective (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 heq

omit [DecidableEq C] in
@[simp] theorem mem_restrict (P : PartialMatching U V) (U₀ : Finset A) (V₀ : Finset B)
    (a : A) (b : B) : (a, b) ∈ (P.restrict U₀ V₀).pairs ↔
      (a, b) ∈ P.pairs ∧ a ∈ U₀ ∧ b ∈ V₀ := Finset.mem_filter

omit [DecidableEq C] in
/-- If an actual pair has one selected endpoint exactly when it has the
other, restriction deletes only whole components and cannot add defect. -/
theorem restrict_defect_le (P : PartialMatching U V) (U₀ : Finset A) (V₀ : Finset B)
    (hU : U₀ ⊆ U) (hV : V₀ ⊆ V)
    (hcompat : ∀ a b, (a, b) ∈ P.pairs → (a ∈ U₀ ↔ b ∈ V₀))
    (x : A → ℝ) (y : B → ℝ) : (P.restrict U₀ V₀).defect x y ≤ P.defect x y := by
  have hpairs : (P.restrict U₀ V₀).pairs ⊆ P.pairs := Finset.filter_subset _ _
  have hleft : U₀ \ (P.restrict U₀ V₀).leftMatched ⊆ U \ P.leftMatched := by
    intro a ha
    obtain ⟨haU, haN⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨hU haU, ?_⟩
    intro haP
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp haP
    apply haN
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, heq⟩
    have hpU : p.1 ∈ U₀ := heq.symm ▸ haU
    exact Finset.mem_filter.mpr ⟨hp, hpU, (hcompat p.1 p.2 hp).mp hpU⟩
  have hright : V₀ \ (P.restrict U₀ V₀).rightMatched ⊆ V \ P.rightMatched := by
    intro b hb
    obtain ⟨hbV, hbN⟩ := Finset.mem_sdiff.mp hb
    refine Finset.mem_sdiff.mpr ⟨hV hbV, ?_⟩
    intro hbP
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hbP
    apply hbN
    apply Finset.mem_image.mpr
    refine ⟨p, ?_, heq⟩
    have hpV : p.2 ∈ V₀ := heq.symm ▸ hbV
    exact Finset.mem_filter.mpr ⟨hp, (hcompat p.1 p.2 hp).mpr hpV, hpV⟩
  unfold defect
  exact add_le_add (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg hpairs (fun _ _ _ => sq_nonneg _))
    (Finset.sum_le_sum_of_subset_of_nonneg hleft (fun _ _ _ => sq_nonneg _)))
    (Finset.sum_le_sum_of_subset_of_nonneg hright (fun _ _ _ => sq_nonneg _))

end TuranUniversality.Weighted.PartialMatching
