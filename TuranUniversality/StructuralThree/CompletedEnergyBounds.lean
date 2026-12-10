module

public import TuranUniversality.StructuralThree.CompletedCrossTerms

@[expose] public section

/-! # Energy estimates at a positive completed score

The actual root-weighted defect controls the sum of the actual seven
physical defects. The anchor reward and the midpoint cross term are
bounded with explicit numerical constants.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted PhysicalPolarization

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem weightedDefect_ge (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (γ : ℝ)
    (hZ : ∀ e, 2*γ ≤ S.moduleWeight z e) :
    γ*totalDefect P x ≤ P.weightedDefect z x := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_right (hZ e) ((P.relation e).defect_nonneg x))
  rw [← Finset.mul_sum] at hs
  unfold totalDefect SaturatedPresentation.weightedDefect
  linarith only [hs]

variable [Nonempty (Roots ⊕ Kinds)]

theorem totalDefect_lt_of_gain (P : SaturatedPresentation S Data Components) (o : Data)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (κ u q γ : ℝ) (hu : 0 ≤ u) (_hq : 0 < q) (hγ : 0 < γ)
    (hκ : κ ≤ u) (ha : core p o ≤ 1/q)
    (hZ : ∀ e, 2*γ ≤ S.moduleWeight (root p) e)
    (hgain : S.macroMaximum < score P o κ p) :
    totalDefect P (core p) < (u/q^3)/γ := by
  have hm := S.jointPhi_le_macroMaximum (Sum.elim (root p) (aggregate P.kind p))
    (aggregate_probability P.kind p hp)
  change S.phi (root p) (aggregate P.kind p) ≤ S.macroMaximum at hm
  have he := weightedDefect_ge P (root p) (core p) γ hZ
  have hr : κ*(core p o)^3 ≤ u/q^3 := by
    have hh := mul_le_mul hκ (pow_le_pow_left₀ (show 0 ≤ core p o from hp.1 _) ha 3)
      (pow_nonneg (show 0 ≤ core p o from hp.1 _) 3) hu
    simpa only [div_pow, one_pow, mul_one_div] using hh
  unfold score at hgain
  apply (lt_div_iff₀ hγ).mpr
  nlinarith only [hgain, hm, he, hr]

omit [Nonempty (Roots ⊕ Kinds)] in
theorem midpoint_cross_bound (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x h : Data → ℝ) (L : ℕ) (K γ N2 : ℝ)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hK : totalDefect P x ≤ K) (hγ : 0 ≤ γ) (hN : 0 ≤ N2)
    (hZ : (∑ r, (z r)^2) ≤ N2) (hsmall : 16*(L:ℝ)*K ≤ γ) :
    |∑ e, S.moduleWeight z e*polar (P.relation e) x h|/4 ≤
      N2/64+γ*totalDefect P h/16 := by
  have hK0 : 0 ≤ K := (totalDefect_nonneg P x).trans hK
  apply cross_young N2 (totalDefect P h) γ _ hN (totalDefect_nonneg P h) hγ
  have hc := cross_sq_le_of_bound P z x h L K hL hK
  have hcoeff : (L:ℝ)*K ≤ γ/16 := by linarith only [hsmall]
  have hZK := mul_le_mul_of_nonneg_left hZ (mul_nonneg (by positivity : (0:ℝ) ≤ L) hK0)
  have hnext := mul_le_mul_of_nonneg_right hcoeff hN
  have hprod : (L:ℝ)*(∑ r, (z r)^2)*K ≤ γ*N2/16 := by
    nlinarith only [hZK, hnext]
  have hlast := mul_le_mul_of_nonneg_right hprod (totalDefect_nonneg P h)
  nlinarith only [hc, hlast]

/-- The cubic loss is absorbed using the two explicit size inequalities. -/
theorem cubic_midpoint_loss (κ u q c C γ a d Y2 N2 D : ℝ)
    (hu : 0 ≤ u) (hq : 0 < q) (hc : 0 < c) (hκ : κ ≤ u)
    (ha0 : 0 ≤ a) (ha : a ≤ 1/q) (hY : 0 ≤ Y2) (hYN : Y2 ≤ N2) (hD : 0 ≤ D)
    (hanchor : d^2 ≤ 2*Y2/c^2+2*C*D)
    (hsmallY : 3*u/(2*q*c^2) ≤ 1/64)
    (hsmallD : 3*u*C/(2*q) ≤ γ/16) :
    3*κ*a*d^2/4 ≤ N2/64+γ*D/16 := by
  have hka : κ*a ≤ u/q := by
    simpa only [mul_one_div] using mul_le_mul hκ ha ha0 hu
  have hcoef : 3*κ*a/4 ≤ 3*u/(4*q) := by
    have ht := mul_le_mul_of_nonneg_left hka (by norm_num : (0:ℝ) ≤ 3/4)
    convert ht using 1 <;> ring
  have hreward : 3*κ*a*d^2/4 ≤ (3*u/(4*q))*(2*Y2/c^2+2*C*D) := by
    have ht := mul_le_mul_of_nonneg_right hcoef (sq_nonneg d)
    have hh := mul_le_mul_of_nonneg_left hanchor (show 0 ≤ 3*u/(4*q) by positivity)
    nlinarith only [ht, hh]
  have hid : (3*u/(4*q))*(2*Y2/c^2+2*C*D) =
      (3*u/(2*q*c^2))*Y2+(3*u*C/(2*q))*D := by
    field_simp
    ring
  rw [hid] at hreward
  have hy := mul_le_mul_of_nonneg_right hsmallY hY
  have hd := mul_le_mul_of_nonneg_right hsmallD hD
  linarith only [hreward, hy, hd, hYN]

end TuranUniversality.StructuralThree.CompletedProfile
