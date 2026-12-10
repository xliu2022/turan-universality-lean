module

public import TuranUniversality.Weighted.Matching

@[expose] public section

/-! # Positive physical ports from a small complete matching defect

The defect includes missing source incidences. Consequently a sufficiently
heavy master has an actual partner, and its partner cannot have small mass.
These statements are about the given matching; no completed matching is
supplied as an additional hypothesis.
-/

namespace TuranUniversality.StructuralThree.MatchingPortBounds

open scoped BigOperators
open Weighted

universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
  {U : Finset A} {V : Finset B}

theorem present_error_le_defect (M : PartialMatching U V) (x : A → ℝ) (y : B → ℝ)
    {a : A} {b : B} (hab : (a,b) ∈ M.pairs) :
    (x a - y b)^2 ≤ M.defect x y := by
  have hp := Finset.single_le_sum (s := M.pairs)
    (f := fun p => (x p.1-y p.2)^2) (fun _ _ => sq_nonneg _) hab
  have hl : 0 ≤ ∑ a ∈ U \ M.leftMatched, (x a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ V \ M.rightMatched, (y b)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold PartialMatching.defect
  linarith

theorem missing_left_sq_le_defect (M : PartialMatching U V) (x : A → ℝ) (y : B → ℝ)
    {a : A} (ha : a ∈ U) (hmissing : ¬ ∃ b, (a,b) ∈ M.pairs) :
    (x a)^2 ≤ M.defect x y := by
  have hnot : a ∉ M.leftMatched := by
    rintro h
    obtain ⟨⟨c,b⟩,hp,hpa⟩ := Finset.mem_image.mp h
    apply hmissing
    change c = a at hpa
    subst c
    exact ⟨b,hp⟩
  have hl := Finset.single_le_sum (s := U \ M.leftMatched)
    (f := fun a => (x a)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_sdiff.mpr ⟨ha,hnot⟩)
  have hp : 0 ≤ ∑ p ∈ M.pairs, (x p.1-y p.2)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ V \ M.rightMatched, (y b)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold PartialMatching.defect
  linarith

/-- Both existence and the quarter-mass estimate follow from the
complete defect, including the source ground when no partner exists. -/
theorem partner_of_small_defect (M : PartialMatching U V) (x : A → ℝ) (y : B → ℝ)
    (a : A) (ha : a ∈ U) (payload : ℝ) (hpayload : 0 < payload)
    (haheavy : payload/2 < x a) (hsmall : M.defect x y < payload^2/16) :
    ∃ b, (a,b) ∈ M.pairs ∧ payload/4 < y b := by
  classical
  have hex : ∃ b, (a,b) ∈ M.pairs := by
    by_contra hmissing
    have hg := missing_left_sq_le_defect M x y ha hmissing
    nlinarith [sq_nonneg (x a-payload/2)]
  obtain ⟨b,hab⟩ := hex
  refine ⟨b,hab,?_⟩
  have he := present_error_le_defect M x y hab
  by_contra hb
  have hb' : y b ≤ payload/4 := le_of_not_gt hb
  have hdiff : payload/4 < x a-y b := by linarith
  nlinarith [sq_nonneg (x a-y b-payload/4)]

/-- The paper's cubic budget is already smaller than a fixed quadratic
budget at the marked payload, because its mass is bounded by total mass. -/
theorem quadratic_of_cubic_budget (a u v γ D : ℝ) (ha : 0 < a)
    (hu : 0 ≤ u) (hav : a ≤ v) (hγ : 128*u*v < γ)
    (hD : D < u*a^3/γ) : D < a^2/128 := by
  have hv : 0 < v := ha.trans_le hav
  have hγpos : 0 < γ := lt_of_le_of_lt (by positivity) hγ
  have hcoef : 128*u*a ≤ γ := le_of_lt
    ((mul_le_mul_of_nonneg_left hav (show 0 ≤ 128*u by positivity)).trans_lt hγ)
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
  have hquot : u*a^3/γ ≤ a^2/128 := by
    apply (div_le_iff₀ hγpos).mpr
    nlinarith
  exact hD.trans_le hquot

end TuranUniversality.StructuralThree.MatchingPortBounds
