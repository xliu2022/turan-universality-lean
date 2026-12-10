module

public import TuranUniversality.StructuralThree.TwoLeafTimeStars

@[expose] public section

/-! # Actual allowed pairs in the constructed two-leaf time link

The only pairs inside one leaf component are the actual H/B siblings
sharing a center. Thus the completed physical time link consists exactly
of all center pairs, all nonsibling leaf pairs, and recorded incidences.
-/

namespace TuranUniversality.StructuralThree.TwoLeafTime.System

open Weighted
open scoped BigOperators

universe u
variable {Data : Type u} [DecidableEq Data] (T : TwoLeafTime.System Data)

set_option backward.isDefEq.respectTransparency false

/-- The actual H/B sibling matching through one common center. -/
def siblings : PartialMatching T.H T.B := T.TH.reverse.compose T.TB.reverse

@[simp] theorem mem_siblings (h b : Data) : (h, b) ∈ T.siblings.pairs ↔
    ∃ c, (c, h) ∈ T.TH.pairs ∧ (c, b) ∈ T.TB.pairs := by
  simp only [siblings, PartialMatching.mem_compose, PartialMatching.mem_reverse]

/-- The entire finite leaf-within-component pair set is exactly the
unordered version of the actual sibling matching. -/
theorem leaf_withinPairs : T.toStarForest.leaves.withinPairs = unorderedPairs T.siblings.pairs := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hsub (by simp : a ∈ ({a, b} : Finset Data))
    have hb := hsub (by simp : b ∈ ({a, b} : Finset Data))
    cases k with
    | inl c =>
        change a ∈ fiber T.TH c.val ∪ fiber T.TB c.val at ha
        change b ∈ fiber T.TH c.val ∪ fiber T.TB c.val at hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact (hab (Finset.card_le_one.mp (fiber_card_le_one T.TH c.val) a ha b hb)).elim
        · exact Finset.mem_image.mpr ⟨(a, b), (T.mem_siblings a b).mpr
            ⟨c.val, (mem_fiber T.TH c.val a).mp ha, (mem_fiber T.TB c.val b).mp hb⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(b, a), (T.mem_siblings b a).mpr
            ⟨c.val, (mem_fiber T.TH c.val b).mp hb, (mem_fiber T.TB c.val a).mp ha⟩,
            Finset.pair_comm b a⟩
        · exact (hab (Finset.card_le_one.mp (fiber_card_le_one T.TB c.val) a ha b hb)).elim
    | inr q =>
        cases q with
        | inl h =>
            have ha' : a = h.val := Finset.mem_singleton.mp ha
            have hb' : b = h.val := Finset.mem_singleton.mp hb
            exact (hab (ha'.trans hb'.symm)).elim
        | inr q =>
            have ha' : a = q.val := Finset.mem_singleton.mp ha
            have hb' : b = q.val := Finset.mem_singleton.mp hb
            exact (hab (ha'.trans hb'.symm)).elim
  · intro hp
    obtain ⟨⟨h, b⟩, hpair, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨c, hch, hcb⟩ := (T.mem_siblings h b).mp hpair
    apply Finset.mem_biUnion.mpr
    refine ⟨.inl ⟨c, T.TH.left_mem _ hch⟩, Finset.mem_univ _, ?_⟩
    apply Finset.mem_powersetCard.mpr
    constructor
    · apply Finset.insert_subset
      · exact Finset.mem_union_left _ ((mem_fiber T.TH c h).mpr hch)
      · exact Finset.singleton_subset_iff.mpr
          (Finset.mem_union_right _ ((mem_fiber T.TB c b).mpr hcb))
    · exact Finset.card_pair (pair_endpoints_ne T.leaves_disjoint
        (T.TH.right_mem (c, h) hch) (T.TB.right_mem (c, b) hcb))

theorem recordedPairs_eq : T.toStarForest.recordedPairs = unorderedPairs (T.TH.pairs ∪ T.TB.pairs) := by
  unfold StarForest.recordedPairs
  rw [T.toStarForest_recorded]

/-- Exact finite pair-set formula for the constructed saturated time link. -/
theorem pairs_eq : T.toStarForest.pairs =
    (T.X.powersetCard 2 ∪ ((T.H ∪ T.B).powersetCard 2 \ unorderedPairs T.siblings.pairs)) ∪
      unorderedPairs (T.TH.pairs ∪ T.TB.pairs) := by
  unfold StarForest.pairs TypePartition.crossPairs
  rw [T.leaf_withinPairs, T.recordedPairs_eq]

/-- All actual unordered incidences of a relation restricted to this
time module's declared vertex domain. -/
noncomputable def relationPairs (R : Data → Data → Prop) : Finset (Finset Data) := by
  classical
  exact unorderedPairs (((T.X ∪ (T.H ∪ T.B)) ×ˢ (T.X ∪ (T.H ∪ T.B))).filter
    fun p => R p.1 p.2)

theorem mem_relationPairs (R : Data → Data → Prop) (p : Finset Data) :
    p ∈ T.relationPairs R ↔
      ∃ a ∈ T.X ∪ (T.H ∪ T.B), ∃ b ∈ T.X ∪ (T.H ∪ T.B), R a b ∧ {a, b} = p := by
  classical
  simp only [relationPairs, unorderedPairs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨⟨ha,hb⟩,hr⟩,hp⟩
    exact ⟨a,ha,b,hb,hr,hp⟩
  · rintro ⟨a,ha,b,hb,hr,hp⟩
    exact ⟨(a,b),⟨⟨ha,hb⟩,hr⟩,hp⟩

/-- Two explicit semantic conditions suffice for the time-link
completion: center--leaf incidences are recorded, and sibling leaves
have no incidence. No saturation of the original relation is assumed. -/
theorem relationPairs_subset (R : Data → Data → Prop)
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hcross : ∀ c ∈ T.X, ∀ l ∈ T.H ∪ T.B, R c l → (c,l) ∈ T.toStarForest.recorded)
    (hnoSibling : ∀ h b, (h,b) ∈ T.siblings.pairs → ¬ R h b) :
    T.relationPairs R ⊆ T.toStarForest.pairs := by
  intro p hp
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := (T.mem_relationPairs R p).mp hp
  have hne : a ≠ b := by
    intro h
    subst b
    exact hirr a hab
  have hcard : ({a,b} : Finset Data).card = 2 := Finset.card_pair hne
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), hcard⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(a,b), hcross a ha b hb hab, rfl⟩
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(b,a), hcross b hb a ha (hsymm hab), Finset.pair_comm b a⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb), hcard⟩, ?_⟩
    intro hwithin
    rw [T.leaf_withinPairs] at hwithin
    obtain ⟨⟨h,q⟩,hsib,heq⟩ := Finset.mem_image.mp hwithin
    have hhq : h ≠ q := pair_endpoints_ne T.leaves_disjoint
      (T.siblings.left_mem _ hsib) (T.siblings.right_mem _ hsib)
    have hh : h = a ∨ h = b := by
      have hm : h ∈ ({a,b} : Finset Data) := heq ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hq : q = a ∨ q = b := by
      have hm : q ∈ ({a,b} : Finset Data) := heq ▸ (by simp)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hh with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hhq rfl
    · exact hnoSibling _ _ hsib hab
    · exact hnoSibling _ _ hsib (hsymm hab)
    · exact hhq rfl

/-- The physical pair-weight identity specialized to the constructed
two-leaf forest, with its explicit time defect. -/
theorem completed_pairs_weight (x : Data → ℝ) :
    (∑ p ∈ T.toStarForest.pairs, ∏ a ∈ p, x a) =
      ((∑ c ∈ T.X, x c)^2 + ((∑ h ∈ T.H, x h) + (∑ b ∈ T.B, x b))^2 - T.defect x) / 2 := by
  rw [T.toStarForest.pairs_weight, T.toStarForest_defect,
    Finset.sum_union T.leaves_disjoint]

/-- Completing only the time link increases its pair weight. The
deducted term is the actual two-leaf time defect. -/
theorem relationPairs_weight_le (R : Data → Data → Prop)
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hcross : ∀ c ∈ T.X, ∀ l ∈ T.H ∪ T.B, R c l → (c,l) ∈ T.toStarForest.recorded)
    (hnoSibling : ∀ h b, (h,b) ∈ T.siblings.pairs → ¬ R h b)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    (∑ p ∈ T.relationPairs R, ∏ a ∈ p, x a) ≤
      ((∑ c ∈ T.X, x c)^2 + ((∑ h ∈ T.H, x h) + (∑ b ∈ T.B, x b))^2 - T.defect x) / 2 := by
  rw [← T.completed_pairs_weight]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (T.relationPairs_subset R hsymm hirr hcross hnoSibling)
    (fun p _ _ => Finset.prod_nonneg fun a _ => hx a)

end TuranUniversality.StructuralThree.TwoLeafTime.System
