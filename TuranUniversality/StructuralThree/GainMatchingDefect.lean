module

public import TuranUniversality.StructuralThree.MatchingComposition
public import TuranUniversality.StructuralThree.EffectiveEnergy

@[expose] public section

/-! # Gain defects on actual typed partial matchings

A missing source incidence costs its own squared mass, not the square of
the gain times that mass. Source and target roles are charged separately.
The associated finite doubling network merges repeated ground positions,
so its actual energy is bounded by the full formal matching defect.
-/

namespace TuranUniversality.Weighted.PartialMatching

open scoped BigOperators

universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
  {U : Finset A} {V : Finset B}

def gainDefect (P : PartialMatching U V) (g : ℝ) (x : A → ℝ) (y : B → ℝ) : ℝ :=
  (∑ p ∈ P.pairs, (g * x p.1 - y p.2)^2) +
    (∑ a ∈ U \ P.leftMatched, (x a)^2) +
    ∑ b ∈ V \ P.rightMatched, (y b)^2

theorem gainDefect_nonneg (P : PartialMatching U V) (g : ℝ) (x : A → ℝ) (y : B → ℝ) :
    0 ≤ P.gainDefect g x y := by
  unfold gainDefect
  positivity

theorem gainDefect_one (P : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    P.gainDefect 1 x y = P.defect x y := by
  simp only [gainDefect, defect, one_mul]

/-- The complete quadratic identity retains unscaled missing-source costs. -/
theorem gainDefect_identity (P : PartialMatching U V) (g : ℝ) (x : A → ℝ) (y : B → ℝ) :
    P.gainDefect g x y =
      (∑ a ∈ U, (x a)^2) + (∑ b ∈ V, (y b)^2) +
      (g^2-1) * (∑ a ∈ P.leftMatched, (x a)^2) - 2*g*P.weight x y := by
  have hl := Finset.sum_sdiff P.leftMatched_subset (f := fun a => (x a)^2)
  have hr := Finset.sum_sdiff P.rightMatched_subset (f := fun b => (y b)^2)
  rw [P.sum_leftMatched] at hl
  rw [P.sum_rightMatched] at hr
  have he : (∑ p ∈ P.pairs, (g*x p.1-y p.2)^2) =
      g^2 * (∑ p ∈ P.pairs, (x p.1)^2) + (∑ p ∈ P.pairs, (y p.2)^2) -
      2*g*P.weight x y := by
    unfold weight
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [gainDefect, he, P.sum_leftMatched]
  linarith

theorem gainDefect_two_identity (P : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    P.gainDefect 2 x y =
      (∑ a ∈ U, (x a)^2) + (∑ b ∈ V, (y b)^2) +
      3 * (∑ a ∈ P.leftMatched, (x a)^2) - 4*P.weight x y := by
  rw [P.gainDefect_identity]
  norm_num

/-- Exact mass-square transport, before discarding unmatched source mass. -/
theorem sum_liftWeight_sq_eq (P : PartialMatching U V) (x : A → ℝ) :
    (∑ b ∈ V, (P.liftWeight x b)^2) = ∑ a ∈ P.leftMatched, (x a)^2 := by
  have hzero (b : B) (_hb : b ∈ V) (hnot : b ∉ P.rightMatched) :
      (P.liftWeight x b)^2 = 0 := by
    rw [P.liftWeight_eq_zero x b]
    · simp
    · rintro ⟨a, ha⟩
      exact hnot (Finset.mem_image.mpr ⟨(a,b),ha,rfl⟩)
  calc
    (∑ b ∈ V, (P.liftWeight x b)^2) =
        ∑ b ∈ P.rightMatched, (P.liftWeight x b)^2 :=
      (Finset.sum_subset P.rightMatched_subset hzero).symm
    _ = ∑ p ∈ P.pairs, (x p.1)^2 := by
      rw [P.sum_rightMatched]
      exact Finset.sum_congr rfl fun p hp => by rw [P.liftWeight_of_pair x hp]
    _ = _ := (P.sum_leftMatched (fun a => (x a)^2)).symm

/-- A target-indexed sum of residuals plus the missing-source squares. -/
theorem gainDefect_targetwise (P : PartialMatching U V) (g : ℝ) (x : A → ℝ) (y : B → ℝ) :
    P.gainDefect g x y =
      (∑ b ∈ V, (g*P.liftWeight x b-y b)^2) +
      ∑ a ∈ U \ P.leftMatched, (x a)^2 := by
  have he : (∑ b ∈ V, (g*P.liftWeight x b-y b)^2) =
      g^2 * (∑ b ∈ V, (P.liftWeight x b)^2) + (∑ b ∈ V, (y b)^2) -
      2*g*(∑ b ∈ V, P.liftWeight x b*y b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [P.sum_liftWeight_sq_eq, P.sum_liftWeight_mul] at he
  have hl := Finset.sum_sdiff P.leftMatched_subset (f := fun a => (x a)^2)
  rw [P.gainDefect_identity, he]
  linarith

theorem gainDefect_pairs_le (P : PartialMatching U V) (g : ℝ) (x : A → ℝ) (y : B → ℝ) :
    (∑ p ∈ P.pairs, (g*x p.1-y p.2)^2) ≤ P.gainDefect g x y := by
  unfold gainDefect
  have hU : 0 ≤ ∑ a ∈ U \ P.leftMatched, (x a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ ∑ b ∈ V \ P.rightMatched, (y b)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

end TuranUniversality.Weighted.PartialMatching

namespace TuranUniversality.StructuralThree.GainMatchingDefect

open scoped BigOperators
open Weighted EffectiveEnergy

universe u
variable {Data : Type u} [DecidableEq Data] {U V : Finset Data}

def doublingNetwork (P : PartialMatching U V) : Network Data (Data × Data) where
  edges := P.pairs
  source := Prod.fst
  target := Prod.snd
  doubling := fun _ => true
  grounded := (U \ P.leftMatched) ∪ (V \ P.rightMatched)

theorem doublingNetwork_energy (P : PartialMatching U V) (x : Data → ℝ) :
    (doublingNetwork P).energy x = P.gainDefect 2 x x -
      ∑ a ∈ (U \ P.leftMatched) ∩ (V \ P.rightMatched), (x a)^2 := by
  have hu := Finset.sum_union_inter (s₁ := U \ P.leftMatched) (s₂ := V \ P.rightMatched)
    (f := fun a => (x a)^2)
  simp only [Network.energy, Network.residual, Network.gain, doublingNetwork,
    ↓reduceIte, PartialMatching.gainDefect]
  linarith

theorem doublingNetwork_energy_le (P : PartialMatching U V) (x : Data → ℝ) :
    (doublingNetwork P).energy x ≤ P.gainDefect 2 x x := by
  rw [doublingNetwork_energy]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem doublingNetwork_step (P : PartialMatching U V) {a b : Data} (h : (a,b) ∈ P.pairs) :
    (doublingNetwork P).Step a b := (doublingNetwork P).forward_step h

theorem missing_source_grounded (P : PartialMatching U V) {a : Data}
    (ha : a ∈ U) (hmissing : ¬ ∃ b, (a,b) ∈ P.pairs) : a ∈ (doublingNetwork P).grounded := by
  apply Finset.mem_union_left
  refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
  intro hm
  obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp hm
  exact hmissing ⟨p.2, by simpa only [← hpa] using hp⟩

end TuranUniversality.StructuralThree.GainMatchingDefect
