module

public import TuranUniversality.StructuralThree.CompletedBounds

@[expose] public section

/-! # The anchored difference bound for completed profiles

Two exhausted active reservoirs bound the kernel direction of their core
difference by the difference of their aggregate type masses. The error is
the actual coordinate oscillation, with no claim that an unproved core
already has a particular oscillation constant.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted

universe u v a
variable {Roots : Type u} {Kinds : Type v} {Data : Type a}
  [Fintype Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data]

omit [Fintype Roots] in
theorem active_mass_lower (kind : Data → Kinds) (φ : Data → ℝ)
    (c : ℝ) (hc : 0 < c) (hφ : ∀ i, c ≤ φ i) (A : Kinds)
    (hA : 0 < (typePartition kind).mass φ A) : c ≤ (typePartition kind).mass φ A := by
  have hn : ((typePartition kind).block A).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [TypePartition.mass, he, Finset.sum_empty] at hA
    exact lt_irrefl 0 hA
  obtain ⟨i, hi⟩ := hn
  exact (hφ i).trans
    (Finset.single_le_sum (fun j _ => hc.le.trans (hφ j)) hi)

omit [Fintype Roots] in
theorem mass_error_bound (kind : Data → Kinds) (φ h : Data → ℝ) (a E : ℝ)
    (herr : ∀ i, |h i-φ i*a| ≤ φ i*E) (A : Kinds) :
    |(typePartition kind).mass h A-(typePartition kind).mass φ A*a| ≤
      (typePartition kind).mass φ A*E := by
  unfold TypePartition.mass
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => herr i)

private theorem anchor_upper (c S a E Y : ℝ) (hc : 0 < c) (hS : c ≤ S)
    (hY : 0 ≤ Y) (h : (a-E)*S ≤ Y) : a ≤ Y/c+E := by
  by_cases ha : 0 ≤ a-E
  · have hb : (a-E)*c ≤ Y := (mul_le_mul_of_nonneg_left hS ha).trans h
    have hd := (le_div_iff₀ hc).mpr hb
    linarith only [hd]
  · have hd : 0 ≤ Y/c := div_nonneg hY hc.le
    linarith

theorem anchored_abs_bound (kind : Data → Kinds) (o : Data)
    (p q : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) (hq : ProbabilityWeights q)
    (φ : Data → ℝ) (c E Y : ℝ) (hc : 0 < c) (hφ : ∀ i, c ≤ φ i) (hY : 0 ≤ Y)
    (hpzero : ∃ A, 0 < (typePartition kind).mass φ A ∧ reservoir p A = 0)
    (hqzero : ∃ A, 0 < (typePartition kind).mass φ A ∧ reservoir q A = 0)
    (herr : ∀ i, |(core q i-core p i)-φ i*(core q o-core p o)| ≤ φ i*E)
    (htype : ∀ A, |aggregate kind q A-aggregate kind p A| ≤ Y) :
    |core q o-core p o| ≤ Y/c+E := by
  let h : Data → ℝ := fun i => core q i-core p i
  let a : ℝ := core q o-core p o
  have hm (A : Kinds) : (typePartition kind).mass h A =
      aggregate kind q A-aggregate kind p A-reservoir q A+reservoir p A := by
    simp only [aggregate, TypePartition.mass, h, Finset.sum_sub_distrib]
    ring
  have he (A : Kinds) := abs_le.mp (mass_error_bound kind φ h a E herr A)
  obtain ⟨A, hA, hzA⟩ := hpzero
  obtain ⟨B, hB, hzB⟩ := hqzero
  have hu : a ≤ Y/c+E := by
    have hmass := (he A).1
    rw [hm A, hzA, add_zero] at hmass
    have hr : 0 ≤ reservoir q A := hq.1 _
    have ht := (abs_le.mp (htype A)).2
    apply anchor_upper c ((typePartition kind).mass φ A) a E Y hc
      (active_mass_lower kind φ c hc hφ A hA) hY
    nlinarith only [hmass, hr, ht]
  have hl : -a ≤ Y/c+E := by
    have hmass := (he B).2
    rw [hm B, hzB, sub_zero] at hmass
    have hr : 0 ≤ reservoir p B := hp.1 _
    have ht := (abs_le.mp (htype B)).1
    apply anchor_upper c ((typePartition kind).mass φ B) (-a) E Y hc
      (active_mass_lower kind φ c hc hφ B hB) hY
    nlinarith only [hmass, hr, ht]
  exact abs_le.mpr ⟨by linarith only [hl], hu⟩

/-- Squared oscillation of the actual signed core difference gives the
quantitative anchor bound used in the completed-score midpoint estimate. -/
theorem anchored_sq_bound (kind : Data → Kinds) (o : Data)
    (p q : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) (hq : ProbabilityWeights q)
    (φ : Data → ℝ) (c C D : ℝ) (hc : 0 < c) (hφ : ∀ i, c ≤ φ i)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hpzero : ∃ A, 0 < (typePartition kind).mass φ A ∧ reservoir p A = 0)
    (hqzero : ∃ A, 0 < (typePartition kind).mass φ A ∧ reservoir q A = 0)
    (hosc : ∀ i, ((core q i-core p i)/φ i-(core q o-core p o))^2 ≤ C*D) :
    (core q o-core p o)^2 ≤
      2*(∑ A, (aggregate kind q A-aggregate kind p A)^2)/c^2+2*C*D := by
  let Y2 : ℝ := ∑ A, (aggregate kind q A-aggregate kind p A)^2
  have hY2 : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCD : 0 ≤ C*D := mul_nonneg hC hD
  have herr (i : Data) : |(core q i-core p i)-φ i*(core q o-core p o)| ≤
      φ i*Real.sqrt (C*D) := by
    have hpφ : 0 < φ i := hc.trans_le (hφ i)
    have ha := Real.abs_le_sqrt (hosc i)
    have hi : (core q i-core p i)-φ i*(core q o-core p o) =
        φ i*((core q i-core p i)/φ i-(core q o-core p o)) := by
      field_simp
    rw [hi, abs_mul, abs_of_pos hpφ]
    exact mul_le_mul_of_nonneg_left ha hpφ.le
  have htype (A : Kinds) : |aggregate kind q A-aggregate kind p A| ≤ Real.sqrt Y2 :=
    Real.abs_le_sqrt (Finset.single_le_sum (fun B _ => sq_nonneg
      (aggregate kind q B-aggregate kind p B)) (Finset.mem_univ A))
  have ha := anchored_abs_bound kind o p q hp hq φ c (Real.sqrt (C*D)) (Real.sqrt Y2)
    hc hφ (Real.sqrt_nonneg Y2) hpzero hqzero herr htype
  have hb : (core q o-core p o)^2 ≤ (Real.sqrt Y2/c+Real.sqrt (C*D))^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr ha
  have hcy : (Real.sqrt Y2/c)^2 = Y2/c^2 := by rw [div_pow, Real.sq_sqrt hY2]
  have hce : (Real.sqrt (C*D))^2 = C*D := Real.sq_sqrt hCD
  change (core q o-core p o)^2 ≤ 2*Y2/c^2+2*C*D
  calc
    _ ≤ (Real.sqrt Y2/c+Real.sqrt (C*D))^2 := hb
    _ ≤ 2*(Real.sqrt Y2/c)^2+2*(Real.sqrt (C*D))^2 := by
      nlinarith only [sq_nonneg (Real.sqrt Y2/c-Real.sqrt (C*D))]
    _ = _ := by rw [hcy, hce]; ring

end TuranUniversality.StructuralThree.CompletedProfile
