module

public import TuranUniversality.StructuralThree.AmbiguityHomogeneity
public import TuranUniversality.Hypergraph.Lagrangian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # The actual cubic path deleting ambiguous mass

Normalizing the retained root and type weights gives a fixed cubic curve.
The cap scales quadratically even across a tie of its two entries, so this
identity proves differentiability without differentiating a minimum.
-/

namespace TuranUniversality.StructuralThree.AmbiguityDeletion

open scoped BigOperators
open Weighted AmbiguityHomogeneity

universe u v w

/-- Retained weights normalized after deleting all ambiguous mass. -/
noncomputable def normalize {V : Type u} (x : V → ℝ) (w : ℝ) : V → ℝ :=
  fun i => x i / (1 - w)

/-- The retained weights when the ambiguous mass has decreased to `ρ`. -/
noncomputable def weights {V : Type u} (x : V → ℝ) (w ρ : ℝ) : V → ℝ :=
  fun i => (1 - ρ) * normalize x w i

theorem weights_eq_scale {V : Type u} (x : V → ℝ) (w ρ : ℝ) :
    weights x w ρ = fun i => ((1 - ρ) / (1 - w)) * x i := by
  funext i
  dsimp [weights, normalize]
  ring

@[simp] theorem weights_zero {V : Type u} (x : V → ℝ) (w : ℝ) :
    weights x w 0 = normalize x w := by
  funext i
  simp [weights]

theorem weights_at_original {V : Type u} (x : V → ℝ) (w : ℝ) (hw : w < 1) :
    weights x w w = x := by
  funext i
  dsimp [weights, normalize]
  field_simp [ne_of_gt (sub_pos.mpr hw)]

theorem normalize_nonneg {V : Type u} (x : V → ℝ) (w : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : w < 1) : ∀ i, 0 ≤ normalize x w i :=
  fun i => div_nonneg (hx i) (sub_pos.mpr hw).le

theorem weights_nonneg {V : Type u} (x : V → ℝ) (w ρ : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : w < 1) (hρ : ρ ≤ w) :
    ∀ i, 0 ≤ weights x w ρ i :=
  fun i => mul_nonneg (sub_nonneg.mpr (hρ.trans hw.le)) (normalize_nonneg x w hx hw i)

variable {Roots : Type u} {Kinds : Type v}

theorem normalize_mass [Fintype Roots] [Fintype Kinds]
    (z : Roots → ℝ) (y : Kinds → ℝ) (w : ℝ) (hw : w < 1)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    rootMass (normalize z w) + typeMass (normalize y w) = 1 := by
  have hm : rootMass z + typeMass y = 1 - w := by linarith
  change (∑ i, z i / (1 - w)) + (∑ A, y A / (1 - w)) = 1
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  change (rootMass z + typeMass y) / (1 - w) = 1
  rw [hm, div_self (ne_of_gt (sub_pos.mpr hw))]

theorem weights_mass [Fintype Roots] [Fintype Kinds]
    (z : Roots → ℝ) (y : Kinds → ℝ) (w ρ : ℝ) (hw : w < 1)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    rootMass (weights z w ρ) + (typeMass (weights y w ρ) + ρ) = 1 := by
  unfold weights
  rw [rootMass_scale, typeMass_scale]
  have h := normalize_mass z y w hw hmass
  linear_combination (1 - ρ) * h

theorem normalize_probability [Fintype Roots] [Fintype Kinds]
    (z : Roots → ℝ) (y : Kinds → ℝ) (w : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A) (hw : w < 1)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    ProbabilityWeights (Sum.elim (normalize z w) (normalize y w)) := by
  constructor
  · intro a
    cases a with
    | inl i => exact normalize_nonneg z w hz hw i
    | inr A => exact normalize_nonneg y w hy hw A
  · rw [Fintype.sum_sum_type]
    exact normalize_mass z y w hw hmass

/-- A general cubic curve, retaining coefficients for later specializations. -/
noncomputable def cubic (A B C u ρ : ℝ) : ℝ :=
  (1 - ρ) ^ 3 * A + (1 - ρ) ^ 2 * ρ * B +
    (1 - ρ) * ρ ^ 2 * C / 2 + u * ρ ^ 3

noncomputable def cubicSlope (A B C u ρ : ℝ) : ℝ :=
  -3 * (1 - ρ) ^ 2 * A + ((1 - ρ) ^ 2 - 2 * (1 - ρ) * ρ) * B +
    (2 * (1 - ρ) * ρ - ρ ^ 2) * C / 2 + 3 * u * ρ ^ 2

noncomputable def cubicMarginal (B C u ρ : ℝ) : ℝ :=
  (1 - ρ) ^ 2 * B + (1 - ρ) * ρ * C + 3 * u * ρ ^ 2

theorem hasDerivAt_cubic (A B C u ρ : ℝ) :
    HasDerivAt (cubic A B C u) (cubicSlope A B C u ρ) ρ := by
  have hρ := hasDerivAt_id' ρ
  have hm := (hasDerivAt_const ρ (1 : ℝ)).fun_sub hρ
  have h := ((((hm.fun_pow 3).mul_const A).fun_add
    (((hm.fun_pow 2).fun_mul hρ).mul_const B)).fun_add
      (((hm.fun_mul (hρ.fun_pow 2)).mul_const C).div_const 2)).fun_add
        ((hρ.fun_pow 3).const_mul u)
  unfold cubic cubicSlope
  convert h using 1
  ring

theorem continuous_cubic (A B C u : ℝ) : Continuous (cubic A B C u) :=
  continuous_iff_continuousAt.mpr fun ρ => (hasDerivAt_cubic A B C u ρ).continuousAt

theorem cubic_euler (A B C u ρ : ℝ) :
    (1 - ρ) * cubicSlope A B C u ρ =
      cubicMarginal B C u ρ - 3 * cubic A B C u ρ := by
  unfold cubicSlope cubicMarginal cubic
  ring

variable [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  {Modules : Type w} [Fintype Modules] [DecidableEq Modules]

/-- The actual capped score on the path, with an ambiguous cubic reward. -/
noncomputable def value (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) : ℝ :=
  S.cappedPhi (weights z w ρ) (weights y w ρ) ρ + u * ρ ^ 3

/-- Its explicit derivative, expressed using the fixed normalized weights. -/
noncomputable def slope (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) : ℝ :=
  cubicSlope (S.phi (normalize z w) (normalize y w))
    (ambiguityCap (normalize z w) + rootMass (normalize z w) * typeMass (normalize y w))
    (rootMass (normalize z w)) u ρ

/-- The actual partial marginal for the ambiguous coordinate. -/
noncomputable def marginal (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) : ℝ :=
  ambiguityCap (weights z w ρ) +
    rootMass (weights z w ρ) * (typeMass (weights y w ρ) + ρ) + 3 * u * ρ ^ 2

/-- This identity holds on the entire real line, including all cap ties. -/
theorem value_eq_polynomial (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    value S z y w u ρ =
      cubic (S.phi (normalize z w) (normalize y w))
        (ambiguityCap (normalize z w) + rootMass (normalize z w) * typeMass (normalize y w))
        (rootMass (normalize z w)) u ρ := by
  unfold value ScalarData.cappedPhi weights cubic
  rw [phi_scale, ambiguityCap_scale, rootMass_scale, typeMass_scale]
  ring

omit [DecidableEq Kinds] in
theorem marginal_eq_polynomial (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    marginal z y w u ρ =
      cubicMarginal
        (ambiguityCap (normalize z w) + rootMass (normalize z w) * typeMass (normalize y w))
        (rootMass (normalize z w)) u ρ := by
  unfold marginal weights cubicMarginal
  rw [ambiguityCap_scale, rootMass_scale, typeMass_scale]
  ring

theorem hasDerivAt_value (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    HasDerivAt (value S z y w u) (slope S z y w u ρ) ρ := by
  have heq : value S z y w u =
      cubic (S.phi (normalize z w) (normalize y w))
        (ambiguityCap (normalize z w) + rootMass (normalize z w) * typeMass (normalize y w))
        (rootMass (normalize z w)) u := by
    funext t
    exact value_eq_polynomial S z y w u t
  rw [heq]
  exact hasDerivAt_cubic _ _ _ _ _

theorem continuous_value (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ) : Continuous (value S z y w u) :=
  continuous_iff_continuousAt.mpr fun ρ => (hasDerivAt_value S z y w u ρ).continuousAt

theorem deriv_value (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    deriv (value S z y w u) ρ = slope S z y w u ρ :=
  (hasDerivAt_value S z y w u ρ).deriv

theorem euler_identity (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    (1 - ρ) * slope S z y w u ρ = marginal z y w u ρ - 3 * value S z y w u ρ := by
  rw [value_eq_polynomial, marginal_eq_polynomial]
  exact cubic_euler _ _ _ _ _

theorem deriv_euler_identity (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u ρ : ℝ) :
    (1 - ρ) * deriv (value S z y w u) ρ =
      marginal z y w u ρ - 3 * value S z y w u ρ := by
  rw [deriv_value]
  exact euler_identity S z y w u ρ

theorem value_at_original (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ) (hw : w < 1) :
    value S z y w u w = S.cappedPhi z y w + u * w ^ 3 := by
  simp only [value, weights_at_original z w hw, weights_at_original y w hw]

@[simp] theorem value_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ) :
    value S z y w u 0 = S.phi (normalize z w) (normalize y w) := by
  simp [value, ScalarData.cappedPhi]

end TuranUniversality.StructuralThree.AmbiguityDeletion
