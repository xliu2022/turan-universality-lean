module

public import TuranUniversality.StructuralThree.CompletedCorePositivity

@[expose] public section

/-! # Positive actual core weights from the fixed structural thresholds -/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted StructuralPhysicalTypes

universe u v a b
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind State terminal) Module)
  {Data : Type a} {Components : Type b}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Nonempty (Roots ⊕ Kind State terminal)]

theorem structural_gain_bounds (ε u : ℝ) (L : ℕ)
    (h : StructuralBlockParameters.Conditions terminal S ε u L)
    (P : SaturatedPresentation S Data Components) (o : Data)
    (p : Coord Roots Data (Kind State terminal) → ℝ) (hp : ProbabilityWeights p)
    (κ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1/6-ε)
    (hgain : S.macroMaximum < score P o κ p) :
    MacroWindow.InBox (Fintype.card Roots : ℝ) (root p) (aggregate P.kind p) ∧
    core p o ≤ 1/(Fintype.card Roots : ℝ) ∧
    ∀ e, 2*completedGamma (Fintype.card Roots) L ≤ S.moduleWeight (root p) e := by
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.score.ambiguity.roots_pos
  have hm := strict_margins_of_gain P o p hp κ u ε L h.score.ambiguity
    hu hκ huε h.score.root_size h.score.type_size hgain
  have hb := MacroWindow.of_strict_margins (Fintype.card Roots : ℝ)
    (root p) (aggregate P.kind p) hq hm.1 hm.2
  have ha : core p o ≤ 1/(Fintype.card Roots : ℝ) :=
    (core_le_aggregate P.kind p hp o).trans (hb.2 (P.kind o)).2
  refine ⟨hb, ha, ?_⟩
  intro e
  have hr (r : Roots) : 1/(2*(Fintype.card Roots : ℝ)) ≤ root p r := by
    apply le_trans _ (hm.1 r).1.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hq]
  have hc : (L:ℝ) ≤ (S.moduleRoots e).card := by exact_mod_cast h.score.block_lower e
  have hs := Finset.sum_le_sum (s := S.moduleRoots e) (fun r _ => hr r)
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  change ((S.moduleRoots e).card : ℝ)*(1/(2*(Fintype.card Roots : ℝ))) ≤
    S.moduleWeight (root p) e at hs
  have ht := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 1/(2*(Fintype.card Roots : ℝ)) by positivity)
  calc
    2*completedGamma (Fintype.card Roots) L =
        (L:ℝ)*(1/(2*(Fintype.card Roots : ℝ))) := by unfold completedGamma; ring
    _ ≤ _ := ht.trans hs

theorem core_positive_of_structural_gain (ε u : ℝ) (L : ℕ)
    (h : StructuralBlockParameters.Conditions terminal S ε u L)
    (hu : 0 < u) (huε : u ≤ 1/6-ε)
    (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ) (hφ : ∀ i, 0 < φ i)
    (hosc : ∀ d : Data → ℝ, ∀ i, (d i/φ i-d o)^2 ≤ 32*totalDefect P d)
    (p : Coord Roots Data (Kind State terminal) → ℝ) (hp : ProbabilityWeights p)
    (κ : ℝ) (hκ : κ ≤ u)
    (hgain : S.macroMaximum < score P o κ p) : ∀ i, 0 < core p i := by
  obtain ⟨_, ha, hZ⟩ := structural_gain_bounds terminal S ε u L h P o p hp κ hu.le hκ huε hgain
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.score.ambiguity.roots_pos
  have hγ := (midpoint_numerical_bounds terminal S ε u L h hu huε).1
  have hsmall : 128*u ≤ completedGamma (Fintype.card Roots) L*(Fintype.card Roots : ℝ) := by
    have hm := h.score.ambiguity.kinds_ge_twelve
    have hc := h.score.core_reserve
    have hm1 : (1:ℝ) ≤ Fintype.card (Kind State terminal) := by linarith only [hm]
    have hh := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 512*u by positivity)
    have heq : completedGamma (Fintype.card Roots) L*(Fintype.card Roots : ℝ) = (L:ℝ)/4 := by
      unfold completedGamma
      field_simp
    rw [heq]
    nlinarith only [hc, hh]
  intro i
  have hb := (core_relative_bounds_of_gain P o φ hosc p hp κ u
    (Fintype.card Roots : ℝ) (completedGamma (Fintype.card Roots) L) hu.le hq hγ
    hκ ha hZ hsmall hgain i).1
  have hpayload := positive_anchor_of_gain P o κ p hp hgain
  have hratio : 0 < core p i/φ i := (half_pos hpayload).trans hb
  simpa using (lt_div_iff₀ (hφ i)).mp hratio

end TuranUniversality.StructuralThree.CompletedProfile
