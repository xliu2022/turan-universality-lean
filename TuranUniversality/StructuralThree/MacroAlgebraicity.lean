module

public import TuranUniversality.StructuralThree.AlgebraicOptimization
public import TuranUniversality.StructuralThree.MacroChartPolynomial
public import TuranUniversality.StructuralThree.MacroStationarity
public import TuranUniversality.StructuralThree.StrictMacroCurvature

@[expose] public section

/-! # Algebraicity of the actual macro optimizer and its value

The actual rational polynomial is restricted to an explicit rational affine
chart. Positivity gives stationarity; the previously proved curvature gives a
nonzero Hessian determinant. The generic algebraic theorem therefore applies
to the actual maximizing weights, with no algebraicity premise.

This establishes algebraicity, not an algorithm for locating or isolating the
optimizer. Effective optimization remains a separate obligation.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted MacroAffineChart

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- A positive actual maximum in the proved curvature box has algebraic
coordinates. Block constancy is used only to select the nonredundant chart. -/
theorem isAlgebraic_of_positive_maximizer (S : ScalarData Roots Kinds Modules)
    (A₀ : Kinds) (p : Roots ⊕ Kinds → ℝ) (L : ℕ) (hq : 0 < Fintype.card Roots)
    (hp : ProbabilityWeights p) (hpos : ∀ a, 0 < p a)
    (hmax : S.jointPhi p = S.macroMaximum)
    (hpblock : S.BlockConstant (fun r => p (.inl r)))
    (hbox : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => p (.inl r)) (fun A => p (.inr A)))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    ∀ a, IsAlgebraic ℚ (p a) := by
  let x := encode S A₀ p
  have hx : decode S A₀ x = p := decode_encode S A₀ p ⟨hp.2, hpblock⟩
  have hposx : ∀ a, 0 < decode S A₀ x a := by simpa only [hx] using hpos
  have hmaxx : S.jointPhi (decode S A₀ x) = S.macroMaximum := by
    simpa only [hx] using hmax
  have hlocal : IsLocalMax (fun z => MvPolynomial.aeval z (S.chartPolynomial A₀)) x := by
    have h := S.isLocalMax_jointPhi_comp (decode S A₀) x
      (continuous_decode S A₀).continuousAt (decodeWithMass_sum S A₀ 1) hposx hmaxx
    simpa only [S.aeval_chartPolynomial] using h
  have hcurv : ∀ d : Coord S A₀ → ℝ, d ≠ 0 →
      deriv (deriv (fun t =>
        MvPolynomial.aeval (PolynomialCalculus.line x d t) (S.chartPolynomial A₀))) 0 < 0 := by
    intro d hd
    have heq : (fun t =>
        MvPolynomial.aeval (PolynomialCalculus.line x d t) (S.chartPolynomial A₀)) =
        fun t => S.jointPhi (PolynomialCalculus.line p (direction S A₀ d) t) := by
      funext t
      rw [S.aeval_chartPolynomial]
      change S.jointPhi (decode S A₀ (fun i => x i + t * d i)) = _
      rw [decode_affine, hx]
      rfl
    rw [heq]
    exact S.jointPhi_line_second_derivative_neg p (direction S A₀ d) L hq hp hpblock
      (direction_blockConstant S A₀ d) (direction_sum S A₀ d)
      ((direction_ne_zero_iff S A₀ d).mpr hd) hbox hL hbase hcorr
  have halg := AlgebraicOptimization.isAlgebraic_of_isLocalMax_of_negative_curvature
    (S.chartPolynomial A₀) x hlocal hcurv
  have h := MacroAffineChart.decode_isAlgebraic S A₀ x halg
  simpa only [hx] using h

/-- Every actual maximizing probability weighting has algebraic coordinates
at the existing explicit localization, averaging, and curvature thresholds.
Positivity, block constancy, and localization are conclusions of old proofs. -/
theorem maximizer_isAlgebraic (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (ε : ℝ) (L : ℕ)
    (hp : ProbabilityWeights p) (hmax : S.jointPhi p = S.macroMaximum)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε) (hεupper : ε ≤ 1 / 6)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    ∀ a, IsAlgebraic ℚ (p a) := by
  obtain ⟨A₀⟩ := Fintype.card_pos_iff.mp hm
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    have hmpos : (0 : ℝ) ≤ Fintype.card Kinds := Nat.cast_nonneg _
    linarith
  have hq : 0 < Fintype.card Roots := by exact_mod_cast hqpos
  exact S.isAlgebraic_of_positive_maximizer A₀ p L hq hp
    (S.maximizer_positive p ε L hp hmax hm hε hεupper hεm hL hlarge hsize hquartic
      hrootSize htypeSize) hmax
    (S.blockConstant_of_eq_macroMaximum p hp hmax hblocks)
    (S.maximizer_inBox p ε L hp hmax hm hε hεupper hεm hL hlarge hsize hquartic
      hrootSize htypeSize) hL hbase hcorr

/-- The chosen actual optimizer, its attained value, and the normalized
three-uniform density value all have algebraicity proofs at the same thresholds. -/
theorem macro_optimizer_algebraic (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε) (hεupper : ε ≤ 1 / 6)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    (∀ a, IsAlgebraic ℚ (S.maximumWeights a)) ∧
      IsAlgebraic ℚ S.macroMaximum ∧ IsAlgebraic ℚ (6 * S.macroMaximum) := by
  have hp := S.maximizer_isAlgebraic S.maximumWeights ε L S.maximumWeights_probability rfl
    hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize hblocks hbase hcorr
  have hB : IsAlgebraic ℚ S.macroMaximum := S.jointPhi_isAlgebraic S.maximumWeights hp
  refine ⟨hp, hB, ?_⟩
  exact (isAlgebraic_algebraMap (R := ℚ) (6 : ℚ)).mul hB

end TuranUniversality.StructuralThree.ScalarData
