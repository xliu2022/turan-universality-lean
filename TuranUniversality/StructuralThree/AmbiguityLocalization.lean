module

public import TuranUniversality.StructuralThree.AmbiguityThresholds
public import TuranUniversality.StructuralThree.AmbiguityDirectionArithmetic

@[expose] public section

/-! # The actual high-score ambiguity direction margin

The direction margin is derived from the proved fine localization of the
actual capped score and explicit finite-data thresholds. It is not an input
certificate. The cubic term here belongs only to the ambiguous mass.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

namespace ScalarData

noncomputable def cappedAmbiguousScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ) : ℝ :=
  S.cappedPhi z y w + u * w ^ 3

theorem cappedAmbiguousScore_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (u : ℝ) :
    S.cappedAmbiguousScore z y 0 u = S.phi z y := by
  simp [cappedAmbiguousScore, cappedPhi]

theorem cappedAmbiguousScore_le_cappedScore (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ε : ℝ)
    (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε) :
    S.cappedAmbiguousScore z y w u ≤ S.cappedScore z y w 0 ε := by
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hcube : w ^ 3 ≤ (typeMass y + w) ^ 3 := by
    gcongr
    linarith
  have hh := mul_le_mul hu hcube (pow_nonneg hw 3) (by linarith : 0 ≤ 1 / 6 - ε)
  unfold cappedAmbiguousScore cappedScore
  linarith

variable [Nonempty (Roots ⊕ Kinds)]

/-- The two directional conclusions hold at every high-score point of the
actual envelope; all localization estimates are proved, rather than supplied. -/
theorem ambiguity_direction_margin (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q P : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hP : P ≤ S.cappedScore z y w Q ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P) :
    3 / ((Fintype.card Roots : ℝ) + 3) < typeMass y ∧
      0 < AmbiguityDirectionArithmetic.d (Fintype.card Roots) (Fintype.card Kinds) ∧
      AmbiguityDirectionArithmetic.d (Fintype.card Roots) (Fintype.card Kinds) ≤
        3 * P - AmbiguityDirectionArithmetic.g (Fintype.card Roots) (typeMass y) -
          rootVariance Finset.univ z / 2 := by
  have hfine := S.fine_localization_near_maximum z y w Q ε P L
    h.kinds_pos hz hy hw hQ hmass h.epsilon_pos h.epsilon_mass h.module_bound
    h.reference_size h.localization_size h.quartic_size hP hnear
  have herr := h.error_components z y Q hQ hfine.2
  exact AmbiguityDirectionArithmetic.high_score_gap
    (Fintype.card Roots) (Fintype.card Kinds)
    ((referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) + 1)
    (S.localizationBudget L ε) P (typeMass y) (rootVariance Finset.univ z)
    (by exact_mod_cast h.roots_pos) h.kinds_ge_twelve (by positivity) h.budget_nonneg
    (h.score_lower P hnear) herr.1 (rootVariance_univ_nonneg z) herr.2
    h.margin_coordinate_size h.margin_value_size

end ScalarData

end TuranUniversality.StructuralThree
