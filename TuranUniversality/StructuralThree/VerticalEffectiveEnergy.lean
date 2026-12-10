module

public import TuranUniversality.StructuralThree.GainMatchingDefect

@[expose] public section

/-! # Global effective time energy from actual unit copies and time leaves

Two actual unit-copy matchings and two actual center--leaf matchings
determine the horizontal-port and output-port routes. Their union is an
actual partial matching, expressing the two coherence conditions. The
complete time arrows are the intersection of these routes. All missing
source and target squares are retained in the gain-two defect.
-/

open scoped BigOperators

namespace TuranUniversality.Weighted.PartialMatching

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {U : Finset A} {V : Finset B} {W : Finset C}

set_option backward.isDefEq.respectTransparency false

omit [DecidableEq C] in
theorem reverse_leftMatched (P : PartialMatching U V) :
    P.reverse.leftMatched = P.rightMatched := by
  unfold leftMatched reverse rightMatched
  rw [Finset.image_image]
  rfl

omit [DecidableEq A] [DecidableEq C] in
theorem liftWeight_sub (P : PartialMatching U V) (x y : A → ℝ) (b : B) :
    P.liftWeight (fun a => x a - y a) b = P.liftWeight x b - P.liftWeight y b := by
  unfold liftWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

/-- Transfer through the actual common port, with zero at an absent route. -/
theorem compose_liftWeight (P : PartialMatching U V) (Q : PartialMatching W V)
    (x : A → ℝ) (c : C) :
    (P.compose Q).liftWeight x c = Q.reverse.liftWeight (P.liftWeight x) c := by
  by_cases hQ : ∃ b, (c, b) ∈ Q.pairs
  · obtain ⟨b, hcb⟩ := hQ
    rw [Q.reverse.liftWeight_of_pair _ ((Q.mem_reverse c b).mpr hcb)]
    by_cases hP : ∃ a, (a, b) ∈ P.pairs
    · obtain ⟨a, hab⟩ := hP
      rw [P.liftWeight_of_pair x hab]
      exact (P.compose Q).liftWeight_of_pair x ((P.mem_compose Q a c).mpr ⟨b, hab, hcb⟩)
    · rw [P.liftWeight_eq_zero x b hP]
      apply liftWeight_eq_zero
      rintro ⟨a, hac⟩
      obtain ⟨d, had, hcd⟩ := (P.mem_compose Q a c).mp hac
      have hdb : d = b := congrArg Prod.snd (Q.left_injective hcd hcb rfl)
      exact hP ⟨a, hdb ▸ had⟩
  · rw [Q.reverse.liftWeight_eq_zero _ c (by simpa only [mem_reverse] using hQ)]
    apply liftWeight_eq_zero
    rintro ⟨a, hac⟩
    obtain ⟨b, _, hcb⟩ := (P.mem_compose Q a c).mp hac
    exact hQ ⟨b, hcb⟩

/-- Every required unmatched source is charged by its actual square. -/
def sourceGround (P : PartialMatching U V) (x : A → ℝ) : ℝ :=
  ∑ a ∈ U \ P.leftMatched, (x a) ^ 2

omit [DecidableEq B] [DecidableEq C] in
theorem sourceGround_nonneg (P : PartialMatching U V) (x : A → ℝ) :
    0 ≤ P.sourceGround x := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq C] in
theorem lift_square_balance (P : PartialMatching U V) (x : A → ℝ) :
    (∑ b ∈ V, (P.liftWeight x b) ^ 2) + P.sourceGround x =
      ∑ a ∈ U, (x a) ^ 2 := by
  rw [P.sum_liftWeight_sq_eq]
  have h := Finset.sum_sdiff P.leftMatched_subset (f := fun a => (x a) ^ 2)
  simpa only [sourceGround, add_comm] using h

omit [DecidableEq C] in
theorem defect_eq_lift_sourceGround (P : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    P.defect x y = (∑ b ∈ V, (P.liftWeight x b - y b) ^ 2) + P.sourceGround x := by
  simpa only [gainDefect_one, one_mul, sourceGround] using P.gainDefect_targetwise 1 x y

end TuranUniversality.Weighted.PartialMatching

namespace TuranUniversality.StructuralThree.VerticalEffectiveEnergy

open Weighted

universe u v w t
variable {Src : Type u} {Tgt : Type v} {HPort : Type w} {BPort : Type t}
  [DecidableEq Src] [DecidableEq Tgt] [DecidableEq HPort] [DecidableEq BPort]
  {S : Finset Src} {T : Finset Tgt} {Hs : Finset HPort} {Bs : Finset BPort}

set_option backward.isDefEq.respectTransparency false

/-- The unit-copy error visible at actual time targets. Unattached ports
are excluded here and remain available for missing-source grounding. -/
def routeCost (J : PartialMatching S Hs) (TH : PartialMatching T Hs)
    (x : Src → ℝ) (h : HPort → ℝ) : ℝ :=
  ∑ d ∈ T, ((J.compose TH).liftWeight x d - TH.reverse.liftWeight h d) ^ 2

theorem routeCost_eq (J : PartialMatching S Hs) (TH : PartialMatching T Hs)
    (x : Src → ℝ) (h : HPort → ℝ) :
    routeCost J TH x h = ∑ b ∈ TH.rightMatched, (J.liftWeight x b - h b) ^ 2 := by
  unfold routeCost
  simp_rw [J.compose_liftWeight TH, ← TH.reverse.liftWeight_sub]
  rw [TH.reverse.sum_liftWeight_sq_eq, TH.reverse_leftMatched]

/-- A source fails to have a route exactly through its own missing unit
incidence or through a unit port not attached to any time target. The
identity counts squared masses without any nonnegativity assumption. -/
theorem route_sourceGround (J : PartialMatching S Hs) (TH : PartialMatching T Hs)
    (x : Src → ℝ) :
    (J.compose TH).sourceGround x = J.sourceGround x +
      ∑ b ∈ Hs \ TH.rightMatched, (J.liftWeight x b) ^ 2 := by
  have hJ := J.lift_square_balance x
  have hR := (J.compose TH).lift_square_balance x
  have hnorm : (∑ d ∈ T, ((J.compose TH).liftWeight x d) ^ 2) =
      ∑ b ∈ TH.rightMatched, (J.liftWeight x b) ^ 2 := by
    simp_rw [J.compose_liftWeight TH]
    rw [TH.reverse.sum_liftWeight_sq_eq, TH.reverse_leftMatched]
  rw [hnorm] at hR
  have hsplit := Finset.sum_sdiff TH.rightMatched_subset
    (f := fun b => (J.liftWeight x b) ^ 2)
  linarith

/-- Actual unit and orphan-port squares pay both the target route cost
and half of every missing-route source square. No square is charged twice. -/
theorem route_cost_grounding (J : PartialMatching S Hs) (TH : PartialMatching T Hs)
    (x : Src → ℝ) (h : HPort → ℝ) :
    routeCost J TH x h + (J.compose TH).sourceGround x / 2 ≤
      J.defect x h + ∑ b ∈ Hs \ TH.rightMatched, (h b) ^ 2 := by
  have hscalar : (∑ b ∈ Hs \ TH.rightMatched, (J.liftWeight x b) ^ 2) ≤
      2 * ((∑ b ∈ Hs \ TH.rightMatched, (J.liftWeight x b - h b) ^ 2) +
        ∑ b ∈ Hs \ TH.rightMatched, (h b) ^ 2) := by
    calc
      _ ≤ ∑ b ∈ Hs \ TH.rightMatched,
          2 * ((J.liftWeight x b - h b) ^ 2 + (h b) ^ 2) := by
        apply Finset.sum_le_sum
        intro b _
        nlinarith [sq_nonneg (J.liftWeight x b - 2 * h b)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hsplit := Finset.sum_sdiff TH.rightMatched_subset
    (f := fun b => (J.liftWeight x b - h b) ^ 2)
  rw [routeCost_eq, route_sourceGround, J.defect_eq_lift_sourceGround]
  nlinarith [J.sourceGround_nonneg x]

/-- The complete arrows are literally the intersection of the two route
pair sets. Intersecting cannot destroy either uniqueness property. -/
def interMatching (P Q : PartialMatching S T) : PartialMatching S T where
  pairs := P.pairs ∩ Q.pairs
  left_mem := fun p hp => P.left_mem p (Finset.mem_inter.mp hp).1
  right_mem := fun p hp => P.right_mem p (Finset.mem_inter.mp hp).1
  left_injective := fun _ hp _ hq heq =>
    P.left_injective (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 heq
  right_injective := fun _ hp _ hq heq =>
    P.right_injective (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 heq

theorem inter_leftMatched (P Q R : PartialMatching S T)
    (hR : R.pairs = P.pairs ∪ Q.pairs) :
    (interMatching P Q).leftMatched = P.leftMatched ∩ Q.leftMatched := by
  ext a
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).1, rfl⟩,
       Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩⟩
  · intro ha
    obtain ⟨hp, hq⟩ := Finset.mem_inter.mp ha
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqa⟩ := Finset.mem_image.mp hq
    have hpR : p ∈ R.pairs := by rw [hR]; exact Finset.mem_union_left _ hp
    have hqR : q ∈ R.pairs := by rw [hR]; exact Finset.mem_union_right _ hq
    have hpq : p = q := R.left_injective hpR hqR (hpa.trans hqa.symm)
    subst q
    exact Finset.mem_image.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hq⟩, hpa⟩

theorem inter_sourceGround_le (P Q R : PartialMatching S T)
    (hR : R.pairs = P.pairs ∪ Q.pairs) (x : Src → ℝ) :
    (interMatching P Q).sourceGround x ≤ P.sourceGround x + Q.sourceGround x := by
  have hsets : S \ (interMatching P Q).leftMatched =
      (S \ P.leftMatched) ∪ (S \ Q.leftMatched) := by
    rw [inter_leftMatched P Q R hR]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    tauto
  unfold PartialMatching.sourceGround
  rw [hsets]
  have he := Finset.sum_union_inter (s₁ := S \ P.leftMatched) (s₂ := S \ Q.leftMatched)
    (f := fun a => (x a) ^ 2)
  have hn : 0 ≤ ∑ a ∈ (S \ P.leftMatched) ∩ (S \ Q.leftMatched), (x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem union_inter_liftWeight (P Q R : PartialMatching S T)
    (hR : R.pairs = P.pairs ∪ Q.pairs) (x : Src → ℝ) (d : Tgt) :
    P.liftWeight x d + Q.liftWeight x d =
      R.liftWeight x d + (interMatching P Q).liftWeight x d := by
  unfold PartialMatching.liftWeight
  rw [hR]
  exact Finset.sum_union_inter.symm

/-- Removing a submatching removes exactly its source masses from the
transferred vector. All remaining target squares fit inside the missing
source square budget of that submatching. -/
theorem submatching_lift_difference_le (C R : PartialMatching S T)
    (hC : C.pairs ⊆ R.pairs) (x : Src → ℝ) :
    (∑ d ∈ T, (R.liftWeight x d - C.liftWeight x d) ^ 2) ≤ C.sourceGround x := by
  classical
  let mask : Src → ℝ := fun a => if a ∈ C.leftMatched then 0 else x a
  have hpoint (d : Tgt) : R.liftWeight mask d = R.liftWeight x d - C.liftWeight x d := by
    by_cases hR : ∃ a, (a, d) ∈ R.pairs
    · obtain ⟨a, had⟩ := hR
      rw [R.liftWeight_of_pair mask had, R.liftWeight_of_pair x had]
      by_cases ha : a ∈ C.leftMatched
      · obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
        have hpad : p = (a, d) := R.left_injective (hC hp) had hpa
        have hCad : (a, d) ∈ C.pairs := hpad ▸ hp
        rw [C.liftWeight_of_pair x hCad]
        have ha' : a ∈ C.leftMatched := Finset.mem_image.mpr ⟨(a, d), hCad, rfl⟩
        simp [mask, ha']
      · have hnone : ¬ ∃ c, (c, d) ∈ C.pairs := by
          rintro ⟨c, hcd⟩
          have hca : c = a := congrArg Prod.fst (R.right_injective (hC hcd) had rfl)
          exact ha (Finset.mem_image.mpr ⟨(c, d), hcd, hca⟩)
        rw [C.liftWeight_eq_zero x d hnone]
        simp [mask, ha]
    · rw [R.liftWeight_eq_zero mask d hR, R.liftWeight_eq_zero x d hR,
        C.liftWeight_eq_zero x d (fun ⟨a, ha⟩ => hR ⟨a, hC ha⟩)]
      simp
  have hmask : (∑ a ∈ S, (mask a) ^ 2) = C.sourceGround x := by
    calc
      (∑ a ∈ S, (mask a) ^ 2) = ∑ a ∈ S \ C.leftMatched, (mask a) ^ 2 := by
        apply (Finset.sum_subset Finset.sdiff_subset ?_).symm
        intro a ha hnot
        have haC : a ∈ C.leftMatched := by
          by_contra h
          exact hnot (Finset.mem_sdiff.mpr ⟨ha, h⟩)
        simp [mask, haC]
      _ = C.sourceGround x := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [mask, (Finset.mem_sdiff.mp ha).2]
  have hbound := R.sum_liftWeight_sq_le mask
  simpa only [hpoint, hmask] using hbound

/-- Completeness costs at most two target residual sums and three missing
source sums. The union matching supplies both coherence conditions. -/
theorem inter_gainDefect_le (P Q R : PartialMatching S T)
    (hR : R.pairs = P.pairs ∪ Q.pairs) (x : Src → ℝ) (z : Tgt → ℝ) :
    (interMatching P Q).gainDefect 2 x z ≤
      2 * (∑ d ∈ T, (P.liftWeight x d + Q.liftWeight x d - z d) ^ 2) +
      3 * (interMatching P Q).sourceGround x := by
  let C := interMatching P Q
  have hC : C.pairs ⊆ R.pairs := by
    intro p hp
    rw [hR]
    exact Finset.mem_union_left _ (Finset.mem_inter.mp hp).1
  have hdiff := submatching_lift_difference_le C R hC x
  have hpoint (d : Tgt) : (2 * C.liftWeight x d - z d) ^ 2 ≤
      2 * ((P.liftWeight x d + Q.liftWeight x d - z d) ^ 2 +
        (R.liftWeight x d - C.liftWeight x d) ^ 2) := by
    have hu := union_inter_liftWeight P Q R hR x d
    change P.liftWeight x d + Q.liftWeight x d = R.liftWeight x d + C.liftWeight x d at hu
    have hid : 2 * C.liftWeight x d - z d =
        (P.liftWeight x d + Q.liftWeight x d - z d) -
          (R.liftWeight x d - C.liftWeight x d) := by linarith
    rw [hid]
    nlinarith [sq_nonneg ((P.liftWeight x d + Q.liftWeight x d - z d) +
      (R.liftWeight x d - C.liftWeight x d))]
  have hsum : (∑ d ∈ T, (2 * C.liftWeight x d - z d) ^ 2) ≤
      2 * ((∑ d ∈ T, (P.liftWeight x d + Q.liftWeight x d - z d) ^ 2) +
        ∑ d ∈ T, (R.liftWeight x d - C.liftWeight x d) ^ 2) := by
    calc
      _ ≤ ∑ d ∈ T, 2 * ((P.liftWeight x d + Q.liftWeight x d - z d) ^ 2 +
          (R.liftWeight x d - C.liftWeight x d) ^ 2) :=
        Finset.sum_le_sum (fun d _ => hpoint d)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  change C.gainDefect 2 x z ≤ _
  rw [C.gainDefect_targetwise]
  change (∑ d ∈ T, (2 * C.liftWeight x d - z d) ^ 2) + C.sourceGround x ≤ _
  linarith

/-- Actual complete time arrows, requiring both copied leaves at the
same target. The route-union hypothesis is needed by the bound, not by
this finite intersection construction. -/
def completeMatching (J : PartialMatching S Hs) (K : PartialMatching S Bs)
    (TH : PartialMatching T Hs) (TB : PartialMatching T Bs) : PartialMatching S T :=
  interMatching (J.compose TH) (K.compose TB)

theorem completeMatching_pairs (J : PartialMatching S Hs) (K : PartialMatching S Bs)
    (TH : PartialMatching T Hs) (TB : PartialMatching T Bs) :
    (completeMatching J K TH TB).pairs = (J.compose TH).pairs ∩ (K.compose TB).pairs := rfl

/-- The actual two-leaf time defect: a center residual, together with
the squares of every horizontal or output leaf having no time target. -/
def timeDefect (TH : PartialMatching T Hs) (TB : PartialMatching T Bs)
    (z : Tgt → ℝ) (h : HPort → ℝ) (b : BPort → ℝ) : ℝ :=
  (∑ d ∈ T, (z d - TH.reverse.liftWeight h d - TB.reverse.liftWeight b d) ^ 2) +
    (∑ p ∈ Hs \ TH.rightMatched, (h p) ^ 2) +
    ∑ p ∈ Bs \ TB.rightMatched, (b p) ^ 2

theorem timeDefect_nonneg (TH : PartialMatching T Hs) (TB : PartialMatching T Bs)
    (z : Tgt → ℝ) (h : HPort → ℝ) (b : BPort → ℝ) : 0 ≤ timeDefect TH TB z h b := by
  unfold timeDefect
  positivity

theorem three_errors_bound (p q r : ℝ) :
    (p + q - r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p + r), sq_nonneg (q + r)]

theorem route_residuals_le (J : PartialMatching S Hs) (K : PartialMatching S Bs)
    (TH : PartialMatching T Hs) (TB : PartialMatching T Bs)
    (x : Src → ℝ) (z : Tgt → ℝ) (h : HPort → ℝ) (b : BPort → ℝ) :
    (∑ d ∈ T, ((J.compose TH).liftWeight x d + (K.compose TB).liftWeight x d - z d) ^ 2) ≤
      3 * (routeCost J TH x h + routeCost K TB x b +
        ∑ d ∈ T, (z d - TH.reverse.liftWeight h d - TB.reverse.liftWeight b d) ^ 2) := by
  calc
    _ ≤ ∑ d ∈ T, 3 *
        (((J.compose TH).liftWeight x d - TH.reverse.liftWeight h d) ^ 2 +
         ((K.compose TB).liftWeight x d - TB.reverse.liftWeight b d) ^ 2 +
         (z d - TH.reverse.liftWeight h d - TB.reverse.liftWeight b d) ^ 2) := by
      apply Finset.sum_le_sum
      intro d _
      convert three_errors_bound
        ((J.compose TH).liftWeight x d - TH.reverse.liftWeight h d)
        ((K.compose TB).liftWeight x d - TB.reverse.liftWeight b d)
        (z d - TH.reverse.liftWeight h d - TB.reverse.liftWeight b d) using 1
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; rfl

/-- The complete global vertical comparison. The supplied union is an
actual partial matching with exactly the two route pair sets, so it records
forward and reverse coherence rather than an assumed energy estimate.
All masses may be arbitrary real numbers. -/
theorem complete_gainDefect_le_six
    (J : PartialMatching S Hs) (K : PartialMatching S Bs)
    (TH : PartialMatching T Hs) (TB : PartialMatching T Bs)
    (R : PartialMatching S T)
    (hR : R.pairs = (J.compose TH).pairs ∪ (K.compose TB).pairs)
    (x : Src → ℝ) (z : Tgt → ℝ) (h : HPort → ℝ) (b : BPort → ℝ) :
    (completeMatching J K TH TB).gainDefect 2 x z ≤
      6 * (J.defect x h + K.defect x b + timeDefect TH TB z h b) := by
  have hcomplete := inter_gainDefect_le (J.compose TH) (K.compose TB) R hR x z
  have hmissing := inter_sourceGround_le (J.compose TH) (K.compose TB) R hR x
  have hJ := route_cost_grounding J TH x h
  have hK := route_cost_grounding K TB x b
  have htarget := route_residuals_le J K TH TB x z h b
  unfold completeMatching timeDefect
  linarith

end TuranUniversality.StructuralThree.VerticalEffectiveEnergy
