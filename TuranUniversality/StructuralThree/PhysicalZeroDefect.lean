module

public import TuranUniversality.StructuralThree.PhysicalScore

@[expose] public section

/-! # Exact zero-defect conditions for actual physical relations

The ordinary and time conditions below are derived from their actual finite
sums of squares. Nonnegative root weights prevent cancellation between
module defects. The data weights may be arbitrary real numbers.
-/

namespace TuranUniversality.Weighted.PartialMatching

open scoped BigOperators

universe u v

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
  {U : Finset A} {V : Finset B}

/-- Zero ordinary defect means equal weights on every recorded pair and
zero weights at every unmatched incidence. -/
theorem defect_eq_zero_iff (D : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    D.defect x y = 0 ↔
      (∀ p ∈ D.pairs, x p.1 = y p.2) ∧
      (∀ a ∈ U \ D.leftMatched, x a = 0) ∧
      (∀ b ∈ V \ D.rightMatched, y b = 0) := by
  have hp : 0 ≤ ∑ p ∈ D.pairs, (x p.1 - y p.2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ ∑ a ∈ U \ D.leftMatched, (x a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ V \ D.rightMatched, (y b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold defect
  rw [add_eq_zero_iff_of_nonneg (add_nonneg hp hl) hr,
    add_eq_zero_iff_of_nonneg hp hl]
  simp only [Finset.sum_sq_eq_zero_iff, sub_eq_zero, and_assoc]

theorem left_matched_of_nonzero (D : PartialMatching U V) (x : A → ℝ) (y : B → ℝ)
    (hzero : D.defect x y = 0) (a : A) (ha : a ∈ U) (hxa : x a ≠ 0) :
    a ∈ D.leftMatched := by
  by_contra hnot
  exact hxa (((D.defect_eq_zero_iff x y).mp hzero).2.1 a (Finset.mem_sdiff.mpr ⟨ha, hnot⟩))

theorem right_matched_of_nonzero (D : PartialMatching U V) (x : A → ℝ) (y : B → ℝ)
    (hzero : D.defect x y = 0) (b : B) (hb : b ∈ V) (hyb : y b ≠ 0) :
    b ∈ D.rightMatched := by
  by_contra hnot
  exact hyb (((D.defect_eq_zero_iff x y).mp hzero).2.2 b (Finset.mem_sdiff.mpr ⟨hb, hnot⟩))

end TuranUniversality.Weighted.PartialMatching

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w t c

namespace StarForest

variable {Data : Type u} [DecidableEq Data] {Components : Type v} [Fintype Components]
  {X Y : Finset Data}

/-- Every actual time component has equal center and leaf mass at zero defect. -/
theorem defect_eq_zero_iff (S : StarForest X Y Components) (x : Data → ℝ) :
    S.defect x = 0 ↔ ∀ k, S.centers.mass x k = S.leaves.mass x k := by
  simp [defect, Finset.sum_sq_eq_zero_iff, sub_eq_zero]

theorem center_weight_eq_leaf_sum (S : StarForest X Y Components) (x : Data → ℝ)
    (hzero : S.defect x = 0) (k : Components) (a : Data) (ha : a ∈ S.centers.block k) :
    x a = ∑ b ∈ S.leaves.block k, x b := by
  have hs : S.centers.block k = {a} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨ha, fun b hb => Finset.card_le_one.mp (S.center_card k) b hb a ha⟩
  have h := (S.defect_eq_zero_iff x).mp hzero k
  simpa only [TypePartition.mass, hs, Finset.sum_singleton] using h

theorem isolated_center_weight_eq_zero (S : StarForest X Y Components) (x : Data → ℝ)
    (hzero : S.defect x = 0) (k : Components) (a : Data) (ha : a ∈ S.centers.block k)
    (hleaves : S.leaves.block k = ∅) : x a = 0 := by
  simpa only [hleaves, Finset.sum_empty] using S.center_weight_eq_leaf_sum x hzero k a ha

theorem isolated_leaf_weight_eq_zero (S : StarForest X Y Components) (x : Data → ℝ)
    (hzero : S.defect x = 0) (k : Components) (hcenters : S.centers.block k = ∅)
    (b : Data) (hb : b ∈ S.leaves.block k) : x b = 0 := by
  have hs : S.leaves.block k = {b} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hb, fun a ha => Finset.card_le_one.mp (S.centerless_leaf_card k hcenters) a ha b hb⟩
  have h := (S.defect_eq_zero_iff x).mp hzero k
  simpa only [TypePartition.mass, hcenters, hs, Finset.sum_empty, Finset.sum_singleton]
    using h.symm

end StarForest

namespace ModuleRelation

variable {Data : Type u} {Kinds : Type v} [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] {I : Finset Data}
  {M : ModuleData Kinds} {P : TypePartition I Kinds}
  {Components : Type w} [Fintype Components]

/-- Concrete balance conditions, read directly from the actual relation. -/
def BalancedWeights (R : ModuleRelation M P Components) (x : Data → ℝ) : Prop :=
  match R with
  | .matching D =>
      (∀ p ∈ D.pairs, x p.1 = x p.2) ∧
      (∀ a ∈ M.leftVertices P \ D.leftMatched, x a = 0) ∧
      (∀ b ∈ M.rightVertices P \ D.rightMatched, x b = 0)
  | .time S => ∀ k, S.centers.mass x k = S.leaves.mass x k

theorem defect_eq_zero_iff_balanced (R : ModuleRelation M P Components) (x : Data → ℝ) :
    R.defect x = 0 ↔ R.BalancedWeights x := by
  cases R with
  | matching D => exact D.defect_eq_zero_iff x x
  | time S => exact S.defect_eq_zero_iff x

end ModuleRelation

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds] [DecidableEq Modules]

theorem moduleWeight_pos (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ)
    (hz : ∀ r, 0 < z r) (e : Modules) (hne : (S.moduleRoots e).Nonempty) :
    0 < S.moduleWeight z e :=
  Finset.sum_pos (fun r _ => hz r) hne

end ScalarData

namespace SaturatedPresentation

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

/-- No cancellation is possible among the actual weighted module defects. -/
theorem weightedDefect_eq_zero_iff (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) :
    P.weightedDefect z x = 0 ↔
      ∀ e, S.moduleWeight z e * (P.relation e).defect x = 0 := by
  have hn (e : Modules) : 0 ≤ S.moduleWeight z e * (P.relation e).defect x :=
    mul_nonneg (Finset.sum_nonneg fun r _ => hz r) ((P.relation e).defect_nonneg x)
  have hsum : (∑ e, S.moduleWeight z e * (P.relation e).defect x) = 0 ↔
      ∀ e, S.moduleWeight z e * (P.relation e).defect x = 0 := by
    simpa only [Finset.mem_univ, forall_const] using
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun e _ => hn e))
  constructor
  · intro hzero
    apply hsum.mp
    unfold weightedDefect at hzero
    linarith
  · intro hzero
    unfold weightedDefect
    rw [hsum.mpr hzero]
    norm_num

theorem relation_defect_eq_zero_of_moduleWeight_pos
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hzero : P.weightedDefect z x = 0)
    (e : Modules) (he : 0 < S.moduleWeight z e) : (P.relation e).defect x = 0 :=
  (mul_eq_zero.mp ((P.weightedDefect_eq_zero_iff z x hz).mp hzero e)).resolve_left (ne_of_gt he)

theorem relation_balanced_of_moduleWeight_pos
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hzero : P.weightedDefect z x = 0)
    (e : Modules) (he : 0 < S.moduleWeight z e) : (P.relation e).BalancedWeights x :=
  ((P.relation e).defect_eq_zero_iff_balanced x).mp
    (P.relation_defect_eq_zero_of_moduleWeight_pos z x hz hzero e he)

theorem relation_defect_eq_zero_of_pos_roots
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 < z r) (hzero : P.weightedDefect z x = 0)
    (e : Modules) (hne : (S.moduleRoots e).Nonempty) : (P.relation e).defect x = 0 :=
  P.relation_defect_eq_zero_of_moduleWeight_pos z x (fun r => (hz r).le) hzero e
    (S.moduleWeight_pos z hz e hne)

theorem relation_balanced_of_pos_roots
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 < z r) (hzero : P.weightedDefect z x = 0)
    (e : Modules) (hne : (S.moduleRoots e).Nonempty) : (P.relation e).BalancedWeights x :=
  ((P.relation e).defect_eq_zero_iff_balanced x).mp
    (P.relation_defect_eq_zero_of_pos_roots z x hz hzero e hne)

/-- Empty root blocks carry no defect weight; every nonempty block is forced
to have zero physical defect when all root weights are strictly positive. -/
theorem weightedDefect_eq_zero_iff_on_nonempty_modules
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 < z r) :
    P.weightedDefect z x = 0 ↔
      ∀ e, (S.moduleRoots e).Nonempty → (P.relation e).defect x = 0 := by
  constructor
  · intro hzero e hne
    exact P.relation_defect_eq_zero_of_pos_roots z x hz hzero e hne
  · intro hzero
    apply (P.weightedDefect_eq_zero_iff z x (fun r => (hz r).le)).mpr
    intro e
    by_cases hne : (S.moduleRoots e).Nonempty
    · rw [hzero e hne, mul_zero]
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [ScalarData.moduleWeight, hempty, Finset.sum_empty, zero_mul]

theorem weightedDefect_eq_zero_iff_balanced_on_nonempty_modules
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 < z r) :
    P.weightedDefect z x = 0 ↔
      ∀ e, (S.moduleRoots e).Nonempty → (P.relation e).BalancedWeights x := by
  rw [P.weightedDefect_eq_zero_iff_on_nonempty_modules z x hz]
  simp only [ModuleRelation.defect_eq_zero_iff_balanced]

end SaturatedPresentation

end TuranUniversality.StructuralThree
