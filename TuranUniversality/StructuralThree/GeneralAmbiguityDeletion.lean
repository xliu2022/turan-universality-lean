module

public import TuranUniversality.StructuralThree.AmbiguityRemoval

@[expose] public section

/-! # Deletion for cubics with controlled actual coefficients

The retained coefficient may include an inner contribution and negative
defects. The other coefficients may also include actual losses. Only upper
bounds are used: none of the four coefficients is assumed nonnegative.
The high-score condition is imposed at the terminal point, and the deletion
barrier supplies it everywhere along the path.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted AmbiguityDeletion AmbiguityHomogeneity

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- Coefficient bounds preserve the actual retained inner contribution in the
upper bound for the cubic, without sign assumptions on the coefficients. -/
theorem controlled_cubic_le_cappedPhi (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u) :
    cubic A B C U ρ ≤
      S.cappedPhi (fun r => (1 - ρ) * z r) (fun a => (1 - ρ) * y a) ρ +
        u * ((typeMass (fun a => (1 - ρ) * y a)) ^ 3 + ρ ^ 3) := by
  have hc : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have ha := mul_le_mul_of_nonneg_left hA (pow_nonneg hc 3)
  have hb := mul_le_mul_of_nonneg_left hB (mul_nonneg (sq_nonneg (1 - ρ)) hρ0)
  have hcc := mul_le_mul_of_nonneg_left hC (mul_nonneg hc (sq_nonneg ρ))
  have hu := mul_le_mul_of_nonneg_left hU (pow_nonneg hρ0 3)
  unfold AmbiguityDeletion.cubic cappedPhi
  rw [phi_scale, ambiguityCap_scale, rootMass_scale, typeMass_scale]
  nlinarith

/-- Both the retained and the ambiguous inner cubes fit inside the total
data-mass cube appearing in the localization envelope. -/
theorem controlled_cubic_le_cappedScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u ε ρ : ℝ)
    (hy : ∀ a, 0 ≤ y a) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u) :
    cubic A B C U ρ ≤
      S.cappedScore (fun r => (1 - ρ) * z r) (fun a => (1 - ρ) * y a) ρ 0 ε := by
  have hc : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hv : 0 ≤ typeMass (fun a => (1 - ρ) * y a) :=
    Finset.sum_nonneg fun a _ => mul_nonneg hc (hy a)
  have hcube : (typeMass (fun a => (1 - ρ) * y a)) ^ 3 + ρ ^ 3 ≤
      (typeMass (fun a => (1 - ρ) * y a) + ρ) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (typeMass (fun a => (1 - ρ) * y a))) hρ0,
      mul_nonneg hv (sq_nonneg ρ)]
  have hreward := mul_le_mul hu hcube
    (add_nonneg (pow_nonneg hv 3) (pow_nonneg hρ0 3)) (by linarith : 0 ≤ 1 / 6 - ε)
  have hpoly := S.controlled_cubic_le_cappedPhi z y A B C U u ρ hρ0 hρ1 hA hB hC hU
  unfold cappedScore
  linarith

omit [Fintype Modules] [DecidableEq Modules] in
/-- The same coefficient bounds control the actual ambiguous marginal. -/
theorem controlled_cubic_marginal_le (_S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (B C U u ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u) :
    cubicMarginal B C U ρ ≤
      ambiguityCap (fun r => (1 - ρ) * z r) +
        rootMass (fun r => (1 - ρ) * z r) *
          (typeMass (fun a => (1 - ρ) * y a) + ρ) + 3 * u * ρ ^ 2 := by
  have hc : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hb := mul_le_mul_of_nonneg_left hB (sq_nonneg (1 - ρ))
  have hcc := mul_le_mul_of_nonneg_left hC (mul_nonneg hc hρ0)
  have hu := mul_le_mul_of_nonneg_left hU (sq_nonneg ρ)
  unfold cubicMarginal
  rw [ambiguityCap_scale, rootMass_scale, typeMass_scale]
  nlinarith

variable [Nonempty (Roots ⊕ Kinds)]

/-- Localization supplies the negative slope on the high-score strip, for
the actual cubic and its actual coefficients. -/
theorem controlled_cubic_slope_le (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u ρ : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ cubic A B C U ρ) :
    cubicSlope A B C U ρ ≤ -S.ambiguityGap / (1 - ρ) := by
  have hc : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  have hzρ : ∀ r, 0 ≤ (1 - ρ) * z r := fun r => mul_nonneg hc (hz r)
  have hyρ : ∀ a, 0 ≤ (1 - ρ) * y a := fun a => mul_nonneg hc (hy a)
  have hmassρ : rootMass (fun r => (1 - ρ) * z r) +
      (typeMass (fun a => (1 - ρ) * y a) + ρ) = 1 := by
    rw [rootMass_scale, typeMass_scale]
    linear_combination (1 - ρ) * hmass
  have hcap := S.controlled_cubic_le_cappedScore z y A B C U u ε ρ
    hy hρ0 hρ1.le hu0 hu hA hB hC hU
  have hmargin := S.ambiguity_direction_margin ε L h
    (fun r => (1 - ρ) * z r) (fun a => (1 - ρ) * y a) ρ 0 (cubic A B C U ρ)
    hzρ hyρ hρ0 (by norm_num) hmassρ hcap hnear
  have hM := (S.controlled_cubic_marginal_le z y B C U u ρ hρ0 hρ1.le hB hC hU).trans
    (S.ambiguous_marginal_le (fun r => (1 - ρ) * z r) (fun a => (1 - ρ) * y a) ρ u
      h.roots_pos hρ0 (by linarith [h.epsilon_pos]) hmassρ hmargin.1.le)
  have hgap := hmargin.2.2
  change S.ambiguityGap ≤ _ at hgap
  apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
  rw [mul_comm, cubic_euler]
  linarith

/-- A high terminal score forces the whole deletion path to remain high.
The exact logarithmic gain dominates a linear penalty in the deleted mass. -/
theorem controlled_cubic_ambiguity_deletion (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (A B C U u w : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a)
    (hmass : rootMass z + typeMass y = 1)
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hA : A ≤ S.phi z y + u * (typeMass y) ^ 3)
    (hB : B ≤ ambiguityCap z + rootMass z * typeMass y)
    (hC : C ≤ rootMass z) (hU : U ≤ u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ cubic A B C U w) :
    (∀ ρ ∈ Set.Icc 0 w, cubic A B C U w ≤ cubic A B C U ρ) ∧
      -S.ambiguityGap * Real.log (1 - w) ≤ A - cubic A B C U w ∧
      S.ambiguityGap * w ≤ -S.ambiguityGap * Real.log (1 - w) := by
  have hc : 0 ≤ 1 - w := sub_nonneg.mpr hw1.le
  have hmassw : rootMass (fun r => (1 - w) * z r) +
      (typeMass (fun a => (1 - w) * y a) + w) = 1 := by
    rw [rootMass_scale, typeMass_scale]
    linear_combination (1 - w) * hmass
  have hcap := S.controlled_cubic_le_cappedScore z y A B C U u ε w
    hy hw0 hw1.le hu0 hu hA hB hC hU
  have hmargin := S.ambiguity_direction_margin ε L h
    (fun r => (1 - w) * z r) (fun a => (1 - w) * y a) w 0 (cubic A B C U w)
    (fun r => mul_nonneg hc (hz r)) (fun a => mul_nonneg hc (hy a))
    hw0 (by norm_num) hmassw hcap hnear
  have hbar := DeletionBarrier.deletion_barrier_of_hasDerivAt
    (cubic A B C U) (cubicSlope A B C U)
    (S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3) S.ambiguityGap w
    hw0 hw1 hmargin.2.1 (fun ρ _ => hasDerivAt_cubic A B C U ρ)
    (fun ρ hρ hp => S.controlled_cubic_slope_le ε L h z y A B C U u ρ
      hz hy hmass hρ.1 (hρ.2.trans_lt hw1) hu0 hu hA hB hC hU hp) hnear
  have hzero : cubic A B C U 0 = A := by simp [AmbiguityDeletion.cubic]
  simpa only [hzero] using hbar

end TuranUniversality.StructuralThree.ScalarData
