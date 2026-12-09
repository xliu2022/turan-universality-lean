module

public import TuranUniversality.StructuralThree.AmbiguityRemoval
public import TuranUniversality.StructuralThree.MacroUniqueness

@[expose] public section

/-! # The ambiguous envelope has the same maximum and a linear deficit

Deletion gives the upper bound in the high-score strip. Below that strip the
score deficit itself pays for the entire ambiguous mass. Thus the conclusion
holds on the full probability simplex, including its boundary.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted AmbiguityDeletion

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The existing uniqueness conditions, added to the explicit deletion bounds. -/
structure AmbiguityRigidityThresholds (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) : Prop extends AmbiguityThresholds S ε L where
  root_window : 256 * (64 * S.localizationBudget L ε +
    2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ)
  type_window : 256 * (64 * S.localizationBudget L ε +
    4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)
  blocks_size : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card
  curvature_base : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ)
  curvature_correction : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
    (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)

namespace ScalarData

theorem ambiguityGap_pos (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L) : 0 < S.ambiguityGap :=
  AmbiguityDirectionArithmetic.d_pos _ _ (by exact_mod_cast h.roots_pos) h.kinds_ge_twelve

theorem ambiguityPenalty_pos (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L) : 0 < S.ambiguityPenalty := by
  have hq : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  exact lt_min (S.ambiguityGap_pos ε L h) (by positivity)

variable [Nonempty (Roots ⊕ Kinds)]

theorem cappedAmbiguousScore_near_deficit (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      S.cappedAmbiguousScore z y w u) :
    S.ambiguityGap * w ≤ S.macroMaximum - S.cappedAmbiguousScore z y w u := by
  have hdel := S.capped_ambiguity_deletion ε L h z y w u hz hy hw hu0 hu hmass hnear
  have hmax := S.jointPhi_le_macroMaximum (Sum.elim (normalize z w) (normalize y w))
    (normalize_probability z y w hz hy hdel.1 hmass)
  change S.phi (normalize z w) (normalize y w) ≤ S.macroMaximum at hmax
  have hg := hdel.2.2.2.trans hdel.2.2.1
  linarith

/-- A global quantitative bound, including points below the localization strip. -/
theorem cappedAmbiguousScore_deficit (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.ambiguityPenalty * w ≤ S.macroMaximum - S.cappedAmbiguousScore z y w u := by
  by_cases hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      S.cappedAmbiguousScore z y w u
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hw).trans
      (S.cappedAmbiguousScore_near_deficit ε L h z y w u hz hy hw hu0 hu hmass hnear)
  · have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
    have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
    have hw1 : w ≤ 1 := by linarith
    have hd := (S.ambiguityPenalty_pos ε L h).le
    have hprod : S.ambiguityPenalty * w ≤ S.ambiguityPenalty := by
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr hw1)]
    have hmin : S.ambiguityPenalty ≤ 1 / (Fintype.card Roots : ℝ) ^ 3 := min_le_right _ _
    linarith

/-- Adding ambiguous vertices and their cubic inner reward cannot raise the
actual macro maximum. -/
theorem cappedAmbiguousScore_le_macroMaximum (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.cappedAmbiguousScore z y w u ≤ S.macroMaximum := by
  have hh := S.cappedAmbiguousScore_deficit ε L h z y w u hz hy hw hu0 hu hmass
  have hp := mul_nonneg (S.ambiguityPenalty_pos ε L h).le hw
  linarith

theorem ambiguity_mass_le_deficit (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    w ≤ (S.macroMaximum - S.cappedAmbiguousScore z y w u) / S.ambiguityPenalty := by
  apply (le_div_iff₀ (S.ambiguityPenalty_pos ε L h)).mpr
  rw [mul_comm]
  exact S.cappedAmbiguousScore_deficit ε L h z y w u hz hy hw hu0 hu hmass

theorem cappedAmbiguousScore_eq_macroMaximum_iff (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.cappedAmbiguousScore z y w u = S.macroMaximum ↔
      w = 0 ∧ S.phi z y = S.macroMaximum := by
  constructor
  · intro heq
    have hdef := S.cappedAmbiguousScore_deficit ε L h z y w u hz hy hw hu0 hu hmass
    have hd := S.ambiguityPenalty_pos ε L h
    rw [heq, sub_self] at hdef
    have hw0 : w = 0 := by nlinarith
    refine ⟨hw0, ?_⟩
    simpa only [hw0, cappedAmbiguousScore_zero] using heq
  · rintro ⟨rfl, hmax⟩
    simpa only [cappedAmbiguousScore_zero] using hmax

/-- With the already proved uniqueness thresholds, the equality case is the
specific actual macro optimizer and zero ambiguous mass. -/
theorem cappedAmbiguousScore_eq_iff_maximumWeights (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ) (h : AmbiguityRigidityThresholds S ε L)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + (typeMass y + w) = 1) :
    S.cappedAmbiguousScore z y w u = S.macroMaximum ↔
      w = 0 ∧ Sum.elim z y = S.maximumWeights := by
  rw [S.cappedAmbiguousScore_eq_macroMaximum_iff ε L h.toAmbiguityThresholds
    z y w u hz hy hw hu0 hu hmass]
  constructor
  · rintro ⟨hw0, hmax⟩
    have hp : ProbabilityWeights (Sum.elim z y) := by
      refine ⟨?_, ?_⟩
      · intro a
        cases a with
        | inl r => exact hz r
        | inr A => exact hy A
      · rw [Fintype.sum_sum_type]
        simpa only [hw0, add_zero, rootMass, typeMass, Sum.elim_inl, Sum.elim_inr] using hmass
    refine ⟨hw0, ?_⟩
    exact S.maximizers_eq (Sum.elim z y) S.maximumWeights ε L hp S.maximumWeights_probability
      hmax rfl h.kinds_pos h.epsilon_pos h.epsilon_le h.epsilon_mass h.module_bound
      h.reference_size h.localization_size h.quartic_size h.root_window h.type_window
      h.blocks_size h.curvature_base h.curvature_correction
  · rintro ⟨hw0, hp⟩
    refine ⟨hw0, ?_⟩
    change S.jointPhi (Sum.elim z y) = S.macroMaximum
    rw [hp]
    rfl

end ScalarData

end TuranUniversality.StructuralThree
