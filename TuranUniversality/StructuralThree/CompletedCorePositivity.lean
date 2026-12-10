module

public import TuranUniversality.StructuralThree.CompletedStructuralOptimizer

@[expose] public section

/-! # Every physical core coordinate is positive at positive gain

The actual squared-energy bound prevents a zero core coordinate. This is
needed for ordinary phase tests and recovery of the whole inner profile.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Nonempty (Roots ⊕ Kinds)]
  {S : ScalarData Roots Kinds Modules}

/-- The relative physical weights lie strictly between one half and three
halves of the anchor mass. No maximizing premise is needed beyond gain. -/
theorem core_relative_bounds_of_gain (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ)
    (hosc : ∀ d : Data → ℝ, ∀ i, (d i/φ i-d o)^2 ≤ 32*totalDefect P d)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (κ u q γ : ℝ) (hu : 0 ≤ u) (hq : 0 < q) (hγ : 0 < γ)
    (hκ : κ ≤ u) (ha : core p o ≤ 1/q)
    (hZ : ∀ e, 2*γ ≤ S.moduleWeight (root p) e)
    (hsmall : 128*u ≤ γ*q)
    (hgain : S.macroMaximum < score P o κ p) (i : Data) :
    core p o/2 < core p i/φ i ∧ core p i/φ i < 3*core p o/2 := by
  let a := core p o
  let D := totalDefect P (core p)
  have ha0 : 0 < a := positive_anchor_of_gain P o κ p hp hgain
  have hm := S.jointPhi_le_macroMaximum (Sum.elim (root p) (aggregate P.kind p))
    (aggregate_probability P.kind p hp)
  change S.phi (root p) (aggregate P.kind p) ≤ S.macroMaximum at hm
  have he := weightedDefect_ge P (root p) (core p) γ hZ
  have hg : γ*D < κ*a^3 := by
    unfold score at hgain
    change γ*D ≤ P.weightedDefect (root p) (core p) at he
    change S.macroMaximum < S.phi (root p) (aggregate P.kind p)-
      P.weightedDefect (root p) (core p)+κ*a^3 at hgain
    linarith only [hgain, hm, he]
  have hka : κ*a ≤ γ/128 := by
    have hku : κ*a ≤ u/q := by
      simpa only [mul_one_div] using mul_le_mul hκ ha ha0.le hu
    have hsize : u/q ≤ γ/128 := by
      apply (div_le_iff₀ hq).mpr
      linarith only [hsmall]
    exact hku.trans hsize
  have hpow := mul_le_mul_of_nonneg_right hka (sq_nonneg a)
  have hD : 32*D < a^2/4 := by
    apply (mul_lt_mul_iff_of_pos_left hγ).mp
    nlinarith only [hg, hpow]
  have ho := (hosc (core p) i).trans_lt hD
  change (core p i/φ i-a)^2 < a^2/4 at ho
  constructor
  · by_contra hh
    have hh' : core p i/φ i ≤ a/2 := le_of_not_gt hh
    have hs : 0 ≤ (a/2-core p i/φ i)*(3*a/2-core p i/φ i) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hs, ho]
  · by_contra hh
    have hh' : 3*a/2 ≤ core p i/φ i := le_of_not_gt hh
    have hs : 0 ≤ (core p i/φ i-a/2)*(core p i/φ i-3*a/2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hs, ho]

end TuranUniversality.StructuralThree.CompletedProfile
