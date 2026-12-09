module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Deletion gains from a derivative bound only on the high-score strip

Continuity and a negative derivative at high-score points force every earlier
point to have value at least the high-score terminal value. This strip
preservation is proved, not assumed. A logarithmic correction then turns the
quantitative derivative bound into the actual deletion gain.
-/

namespace TuranUniversality.StructuralThree.DeletionBarrier

open Set
open scoped Topology

/-- A continuous function whose derivative is strictly negative at every
high-score point cannot reach a high terminal value from a smaller earlier
value. Differentiability is needed only on the high-score strip, including
its endpoints. -/
theorem path_ge_terminal_of_high_deriv_neg (f df : ℝ → ℝ) (T a b : ℝ)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, T ≤ f t → HasDerivAt f (df t) t)
    (hneg : ∀ t ∈ Icc a b, T ≤ f t → df t < 0)
    (hterminal : T ≤ f b) : ∀ t ∈ Icc a b, f b ≤ f t := by
  intro t ht
  have hsub : Icc t b ⊆ Icc a b := fun x hx => ⟨ht.1.trans hx.1, hx.2⟩
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc t b).Nonempty from ⟨t, le_rfl, ht.2⟩) (hcont.mono hsub)
  have hbc : f b ≤ f c := hmax ⟨ht.2, le_rfl⟩
  have hhigh : T ≤ f c := hterminal.trans hbc
  have hdc := hderiv c (hsub hc) hhigh
  have hdcneg := hneg c (hsub hc) hhigh
  have hcone : t - c ∈ posTangentConeAt (Icc t b) c :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc t b).segment_subset hc ⟨le_rfl, ht.2⟩)
  have hnonpos := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    hdc.hasFDerivAt.hasFDerivWithinAt hcone
  have hmul : (t - c) * df c ≤ 0 := by simpa using hnonpos
  have hct : c ≤ t := by
    by_contra h
    have htc : t < c := lt_of_not_ge h
    have hpos : 0 < (t - c) * df c :=
      mul_pos_of_neg_of_neg (sub_neg.mpr htc) hdcneg
    linarith
  have hceq : c = t := le_antisymm hct hc.1
  simpa only [hceq] using hbc

/-- The logarithmic gain always dominates the linear deletion gain. -/
theorem linear_gain_le_log_gain (d w : ℝ) (hd : 0 ≤ d) (hw : w < 1) :
    d * w ≤ -d * Real.log (1 - w) := by
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hw)
  calc
    d * w = -d * ((1 - w) - 1) := by ring
    _ ≤ -d * Real.log (1 - w) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hd)

/-- A derivative bound imposed only when the score is at least `T` gives
both preservation of the entire high-score path and the exact logarithmic
gain. The high-score property of the path is a conclusion. -/
theorem deletion_barrier (f df : ℝ → ℝ) (T d w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w < 1) (hd : 0 < d)
    (hcont : ContinuousOn f (Icc 0 w))
    (hderiv : ∀ t ∈ Icc 0 w, T ≤ f t → HasDerivAt f (df t) t)
    (hstrip : ∀ t ∈ Icc 0 w, T ≤ f t → df t ≤ -d / (1 - t))
    (hterminal : T ≤ f w) :
    (∀ t ∈ Icc 0 w, f w ≤ f t) ∧
      -d * Real.log (1 - w) ≤ f 0 - f w ∧
      d * w ≤ -d * Real.log (1 - w) := by
  have hpath : ∀ t ∈ Icc 0 w, f w ≤ f t := by
    apply path_ge_terminal_of_high_deriv_neg f df T 0 w hcont hderiv
      (fun t ht hhigh => ?_) hterminal
    exact lt_of_le_of_lt (hstrip t ht hhigh)
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (by linarith [ht.2]))
  refine ⟨hpath, ?_, linear_gain_le_log_gain d w hd.le hw1⟩
  have hhigh (t : ℝ) (ht : t ∈ Icc 0 w) : T ≤ f t :=
    hterminal.trans (hpath t ht)
  have hlog (t : ℝ) (ht : t ∈ Icc 0 w) :
      HasDerivAt (fun x => d * Real.log (1 - x)) (-d / (1 - t)) t := by
    have hne : 1 - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    convert (((hasDerivAt_id' t).const_sub 1).log hne).const_mul d using 1
    ring
  have hgcont : ContinuousOn (fun t => f t - d * Real.log (1 - t)) (Icc 0 w) :=
    hcont.sub (fun t ht => (hlog t ht).continuousAt.continuousWithinAt)
  have hg : AntitoneOn (fun t => f t - d * Real.log (1 - t)) (Icc 0 w) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 w) hgcont
      (f' := fun t => df t - (-d / (1 - t)))
    · intro t ht
      have ht' : t ∈ Icc 0 w := interior_subset ht
      exact ((hderiv t ht' (hhigh t ht')).fun_sub (hlog t ht')).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 w := interior_subset ht
      exact sub_nonpos.mpr (hstrip t ht' (hhigh t ht'))
  have hgain := hg (show (0 : ℝ) ∈ Icc 0 w from ⟨le_rfl, hw0⟩)
    (show w ∈ Icc 0 w from ⟨hw0, le_rfl⟩) hw0
  simp only [sub_zero, Real.log_one, mul_zero] at hgain
  linarith

/-- A convenient wrapper for paths with a derivative at every point of the
closed interval. The high-score derivative bound is still only conditional. -/
theorem deletion_barrier_of_hasDerivAt (f df : ℝ → ℝ) (T d w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w < 1) (hd : 0 < d)
    (hderiv : ∀ t ∈ Icc 0 w, HasDerivAt f (df t) t)
    (hstrip : ∀ t ∈ Icc 0 w, T ≤ f t → df t ≤ -d / (1 - t))
    (hterminal : T ≤ f w) :
    (∀ t ∈ Icc 0 w, f w ≤ f t) ∧
      -d * Real.log (1 - w) ≤ f 0 - f w ∧
      d * w ≤ -d * Real.log (1 - w) :=
  deletion_barrier f df T d w hw0 hw1 hd
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht _ => hderiv t ht) hstrip hterminal

end TuranUniversality.StructuralThree.DeletionBarrier
