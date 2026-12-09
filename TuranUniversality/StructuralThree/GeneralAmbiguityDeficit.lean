module

public import TuranUniversality.StructuralThree.GeneralAmbiguityDeletion
public import TuranUniversality.StructuralThree.AmbiguousMaximum

@[expose] public section

/-! # The global deficit for a controlled actual cubic

An upper bound for the fully deleted endpoint and the macro maximum controls
the entire cubic path. The high-score case follows from the proved deletion
barrier; below that strip the score deficit pays for all ambiguous mass.
The endpoint `w = 1` is included and excluded only when a high score forces it.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted AmbiguityDeletion AmbiguityHomogeneity

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

theorem controlled_cubic_lt_one_of_high_score (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u w : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ cubic A B C U w) :
    w < 1 := by
  have hc : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hzρ : ∀ r, 0 ≤ (1 - w) * z r := fun r => mul_nonneg hc (hz r)
  have hyρ : ∀ a, 0 ≤ (1 - w) * y a := fun a => mul_nonneg hc (hy a)
  have hmassw : rootMass (fun r => (1 - w) * z r) +
      (typeMass (fun a => (1 - w) * y a) + w) = 1 := by
    rw [rootMass_scale, typeMass_scale]
    linear_combination (1 - w) * hmass
  have hcap := S.controlled_cubic_le_cappedScore z y A B C U u ε w
    hy hw0 hw1 hu0 hu hA hB hC hU
  have hmargin := S.ambiguity_direction_margin ε L h
    (fun r => (1 - w) * z r) (fun a => (1 - w) * y a) w 0 (cubic A B C U w)
    hzρ hyρ hw0 (by norm_num) hmassw hcap hnear
  have hq : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  have hv : 0 < typeMass (fun a => (1 - w) * y a) :=
    (by positivity : (0 : ℝ) < 3 / ((Fintype.card Roots : ℝ) + 3)).trans hmargin.1
  have hs : 0 ≤ rootMass (fun r => (1 - w) * z r) :=
    Finset.sum_nonneg fun r _ => hzρ r
  linarith

/-- A bound for the fully deleted endpoint, at least the macro maximum,
yields a global deficit estimate for the actual cubic coefficients. -/
theorem controlled_cubic_deficit (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u w F : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hF : S.macroMaximum ≤ F) (hAF : A ≤ F) :
    S.ambiguityPenalty * w ≤ F - cubic A B C U w := by
  by_cases hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ cubic A B C U w
  · have hwlt := S.controlled_cubic_lt_one_of_high_score ε L h z y A B C U u w
      hz hy hmass hw0 hw1 hu0 hu hA hB hC hU hnear
    have hdel := S.controlled_cubic_ambiguity_deletion ε L h z y A B C U u w
      hz hy hmass hw0 hwlt hu0 hu hA hB hC hU hnear
    have hpen : S.ambiguityPenalty * w ≤ S.ambiguityGap * w :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
    exact hpen.trans ((hdel.2.2.trans hdel.2.1).trans (sub_le_sub_right hAF _))
  · have hpen : S.ambiguityPenalty * w ≤ S.ambiguityPenalty := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw1 (S.ambiguityPenalty_pos ε L h).le
    have hmin : S.ambiguityPenalty ≤ 1 / (Fintype.card Roots : ℝ) ^ 3 := min_le_right _ _
    linarith

theorem controlled_cubic_le_upper (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u w F : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hF : S.macroMaximum ≤ F) (hAF : A ≤ F) : cubic A B C U w ≤ F := by
  have hdef := S.controlled_cubic_deficit ε L h z y A B C U u w F
    hz hy hmass hw0 hw1 hu0 hu hA hB hC hU hF hAF
  have hnonneg := mul_nonneg (S.ambiguityPenalty_pos ε L h).le hw0
  linarith

/-- Dividing by the proved positive penalty gives an explicit ambiguous-mass
bound from the score deficit. -/
theorem controlled_cubic_mass_le_deficit (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u w F : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hF : S.macroMaximum ≤ F) (hAF : A ≤ F) :
    w ≤ (F - cubic A B C U w) / S.ambiguityPenalty := by
  apply (le_div_iff₀ (S.ambiguityPenalty_pos ε L h)).mpr
  rw [mul_comm]
  exact S.controlled_cubic_deficit ε L h z y A B C U u w F
    hz hy hmass hw0 hw1 hu0 hu hA hB hC hU hF hAF

end TuranUniversality.StructuralThree.ScalarData
