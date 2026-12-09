module

public import TuranUniversality.StructuralThree.FineLocalization

@[expose] public section

/-! # Explicit thresholds for deleting ambiguous mass

The hypotheses below are numerical conditions on the existing finite data.
They contain no deletion, maximum, derivative, or classification conclusion.
The last two bounds make the formerly asymptotic ambiguity margin explicit.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

structure AmbiguityThresholds (S : ScalarData Roots Kinds Modules) (ε : ℝ) (L : ℕ) : Prop where
  kinds_pos : 0 < Fintype.card Kinds
  epsilon_pos : 0 < ε
  epsilon_le : ε ≤ 1 / 6
  epsilon_mass : 2 ≤ ε * (Fintype.card Kinds : ℝ)
  module_bound : ∀ e, (S.moduleRoots e).card ≤ L
  reference_size : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
    Fintype.card Roots
  localization_size : 3456 ≤ ε * (Fintype.card Roots : ℝ)
  quartic_size : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
    ε ^ 3 * (Fintype.card Roots : ℝ)
  margin_coordinate_size : 2048 * (Fintype.card Kinds : ℝ) * S.localizationBudget L ε ≤
    (Fintype.card Roots : ℝ)
  margin_value_size : 32 * (16 * S.localizationBudget L ε +
    3 * ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1)) ≤
    (Fintype.card Roots : ℝ)

namespace AmbiguityThresholds

variable {S : ScalarData Roots Kinds Modules} {ε : ℝ} {L : ℕ}

theorem roots_pos (h : AmbiguityThresholds S ε L) : 0 < Fintype.card Roots := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hm := h.kinds_pos
  have hq := h.reference_size
  omega

theorem kinds_le_roots (h : AmbiguityThresholds S ε L) :
    Fintype.card Kinds ≤ Fintype.card Roots := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq := h.reference_size
  omega

theorem kinds_ge_twelve (h : AmbiguityThresholds S ε L) :
    (12 : ℝ) ≤ Fintype.card Kinds := by
  have hm0 : (0 : ℝ) ≤ Fintype.card Kinds := Nat.cast_nonneg _
  have hεm := h.epsilon_mass
  have hh := mul_le_mul_of_nonneg_right h.epsilon_le hm0
  linarith

theorem budget_nonneg (_h : AmbiguityThresholds S ε L) :
    0 ≤ S.localizationBudget L ε := by
  unfold ScalarData.localizationBudget
  exact LocalizationBootstrap.budget_nonneg _ _ _ (by positivity) (by positivity)

variable [Nonempty (Roots ⊕ Kinds)]

theorem score_lower (h : AmbiguityThresholds S ε L) (P : ℝ)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) -
      ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1) /
        (Fintype.card Roots : ℝ) ^ 3 ≤ P := by
  have href := S.reference_lower L h.roots_pos h.kinds_le_roots h.module_bound
  have hmax := S.reference_le_macroMaximum h.roots_pos h.kinds_le_roots
  rw [add_div]
  linarith

omit [Nonempty (Roots ⊕ Kinds)] in
/-- Extract the two scalar estimates used by the ambiguity direction bound. -/
theorem error_components (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (herr : localizationError z y Q ≤
      S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3) :
    (typeMass y - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 ≤
      2 * (Fintype.card Kinds : ℝ) * S.localizationBudget L ε /
        (Fintype.card Roots : ℝ) ^ 3 ∧
      rootVariance Finset.univ z ≤
        32 * S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hm : (0 : ℝ) < Fintype.card Kinds := by exact_mod_cast h.kinds_pos
  have hV := rootVariance_univ_nonneg z
  have hW := rootVariance_univ_nonneg y
  have hsq : 0 ≤
      (typeMass y - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 /
        (2 * (Fintype.card Kinds : ℝ)) := by positivity
  unfold localizationError at herr
  constructor
  · have hpart :
        (typeMass y - (Fintype.card Kinds : ℝ) / (2 * (Fintype.card Roots : ℝ))) ^ 2 /
          (2 * (Fintype.card Kinds : ℝ)) ≤
        S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by linarith
    have hh := (div_le_iff₀ (show 0 < 2 * (Fintype.card Kinds : ℝ) by positivity)).mp hpart
    convert hh using 1
    ring
  · rw [mul_div_assoc]
    linarith

end AmbiguityThresholds

end TuranUniversality.StructuralThree
