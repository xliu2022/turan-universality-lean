module

public import TuranUniversality.StructuralThree.AmbiguityLocalization
public import TuranUniversality.StructuralThree.AmbiguityDeletionPath
public import TuranUniversality.StructuralThree.DeletionBarrier

@[expose] public section

/-! # Deleting actual capped ambiguous mass strictly improves high scores

The high-score strip is preserved by the deletion barrier theorem. Its
derivative hypothesis is supplied here by actual localization, the explicit
direction margin, and the exact cubic deletion path.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted AmbiguityDeletion

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

noncomputable def ambiguityGap (_S : ScalarData Roots Kinds Modules) : ℝ :=
  AmbiguityDirectionArithmetic.d (Fintype.card Roots) (Fintype.card Kinds)

noncomputable def ambiguityPenalty (S : ScalarData Roots Kinds Modules) : ℝ :=
  min S.ambiguityGap (1 / (Fintype.card Roots : ℝ) ^ 3)

omit [Fintype Modules] [DecidableEq Modules] in
theorem ambiguous_marginal_le (_S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hq : 0 < Fintype.card Roots) (hw : 0 ≤ w) (hu : u ≤ 1 / 6)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hv : 3 / ((Fintype.card Roots : ℝ) + 3) ≤ typeMass y) :
    ambiguityCap z + rootMass z * (typeMass y + w) + 3 * u * w ^ 2 ≤
      AmbiguityDirectionArithmetic.g (Fintype.card Roots) (typeMass y) +
        rootVariance Finset.univ z / 2 := by
  have hqR : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hs : rootMass z = 1 - (typeMass y + w) := by linarith
  have hcap := min_le_right
    (coeffB (Fintype.card Roots) * (rootMass z) ^ 2)
    (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
      rootVariance Finset.univ z / 2)
  change ambiguityCap z ≤ _ at hcap
  calc
    _ ≤ (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
        rootVariance Finset.univ z / 2) + rootMass z * (typeMass y + w) +
        3 * u * w ^ 2 := by linarith
    _ = AmbiguityDirectionArithmetic.g (Fintype.card Roots) (typeMass y + w) +
        3 * u * w ^ 2 + rootVariance Finset.univ z / 2 := by
      rw [hs]
      unfold AmbiguityDirectionArithmetic.g
      ring
    _ ≤ _ := by
      have hh := AmbiguityDirectionArithmetic.g_add_le _ _ _ _ hqR hw hv hu
      linarith

variable [Nonempty (Roots ⊕ Kinds)]

theorem ambiguity_lt_one_of_high_score (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      S.cappedAmbiguousScore z y w u) : w < 1 := by
  have hmargin := S.ambiguity_direction_margin ε L h z y w 0
    (S.cappedAmbiguousScore z y w u) hz hy hw (by norm_num) hmass
    (S.cappedAmbiguousScore_le_cappedScore z y w u ε hy hw hu0 hu) hnear
  have hq : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  have hpositive : 0 < typeMass y := (by positivity :
    (0 : ℝ) < 3 / ((Fintype.card Roots : ℝ) + 3)).trans hmargin.1
  have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  linarith

theorem ambiguity_path_slope_le (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A)
    (hw1 : w < 1) (hρ : ρ ∈ Set.Icc 0 w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      value S z y w u ρ) :
    slope S z y w u ρ ≤ -S.ambiguityGap / (1 - ρ) := by
  have hzρ := weights_nonneg z w ρ hz hw1 hρ.2
  have hyρ := weights_nonneg y w ρ hy hw1 hρ.2
  have hmassρ := weights_mass z y w ρ hw1 hmass
  have hcap := S.cappedAmbiguousScore_le_cappedScore
    (weights z w ρ) (weights y w ρ) ρ u ε hyρ hρ.1 hu0 hu
  change value S z y w u ρ ≤ _ at hcap
  have hmargin := S.ambiguity_direction_margin ε L h
    (weights z w ρ) (weights y w ρ) ρ 0 (value S z y w u ρ)
    hzρ hyρ hρ.1 (by norm_num) hmassρ hcap hnear
  have hM := S.ambiguous_marginal_le (weights z w ρ) (weights y w ρ) ρ u
    h.roots_pos hρ.1 (by linarith [h.epsilon_pos]) hmassρ hmargin.1.le
  change marginal z y w u ρ ≤ _ at hM
  have hgap := hmargin.2.2
  change S.ambiguityGap ≤ _ at hgap
  apply (le_div_iff₀ (show 0 < 1 - ρ by linarith [hρ.2])).mpr
  rw [mul_comm, euler_identity]
  linarith

/-- The whole deletion path remains high, and its exact logarithmic gain
dominates a linear penalty in the removed mass. -/
theorem capped_ambiguity_deletion (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      S.cappedAmbiguousScore z y w u) :
    w < 1 ∧
      (∀ ρ ∈ Set.Icc 0 w, S.cappedAmbiguousScore z y w u ≤ value S z y w u ρ) ∧
      -S.ambiguityGap * Real.log (1 - w) ≤
        S.phi (normalize z w) (normalize y w) - S.cappedAmbiguousScore z y w u ∧
      S.ambiguityGap * w ≤ -S.ambiguityGap * Real.log (1 - w) := by
  have hw1 := S.ambiguity_lt_one_of_high_score ε L h z y w u hz hy hw hu0 hu hmass hnear
  have hmargin := S.ambiguity_direction_margin ε L h z y w 0
    (S.cappedAmbiguousScore z y w u) hz hy hw (by norm_num) hmass
    (S.cappedAmbiguousScore_le_cappedScore z y w u ε hy hw hu0 hu) hnear
  have hbar := DeletionBarrier.deletion_barrier_of_hasDerivAt
    (value S z y w u) (slope S z y w u)
    (S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3) S.ambiguityGap w
    hw hw1 hmargin.2.1 (fun ρ _ => hasDerivAt_value S z y w u ρ)
    (fun ρ hρ hp => S.ambiguity_path_slope_le ε L h z y w u ρ
      hz hy hw1 hρ hu0 hu hmass hp)
    (by simpa only [value_at_original S z y w u hw1, cappedAmbiguousScore] using hnear)
  refine ⟨hw1, ?_⟩
  simpa only [value_at_original S z y w u hw1, value_zero, cappedAmbiguousScore] using hbar

end TuranUniversality.StructuralThree.ScalarData
