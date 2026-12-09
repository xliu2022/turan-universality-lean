module

public import TuranUniversality.StructuralThree.CappedFineLocalization
public import TuranUniversality.StructuralThree.MacroMaximum
public import TuranUniversality.StructuralThree.LocalizationCoordinates

@[expose] public section

/-! # Localization and positivity at the actual macro maximum

The near-maximum strip is measured against the attained maximum of the actual
finite macro polynomial. Its maximizers lie in explicit root/type windows,
and consequently in the positive simplex. Uniqueness and algebraicity are
separate obligations and are not assumed or asserted here.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- A macro point is bounded by the zero-defect cap when its cubic reward is
nonnegative. This is the bridge from the actual macro polynomial to the cap. -/
theorem phi_le_cappedScore_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (ε : ℝ)
    (hy : ∀ A, 0 ≤ y A) (hεupper : ε ≤ 1 / 6) :
    S.phi z y ≤ S.cappedScore z y 0 0 ε := by
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hreward : 0 ≤ (1 / 6 - ε) * (typeMass y) ^ 3 :=
    mul_nonneg (sub_nonneg.mpr hεupper) (pow_nonneg hv 3)
  simpa only [cappedScore, cappedPhi, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero, sub_zero] using
    (le_add_of_nonneg_right hreward : S.phi z y ≤ S.phi z y + (1 / 6 - ε) * (typeMass y) ^ 3)

variable [Nonempty (Roots ⊕ Kinds)]

/-- The fine localization estimate in the strip below the actual macro maximum. -/
theorem fine_localization_near_maximum (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hP : P ≤ S.cappedScore z y w Q ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P) :
    typeMass y + w ≤ S.localizationRadius L ε / (Fintype.card Roots : ℝ) ∧
    localizationError z y Q ≤ S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  apply S.fine_localization_near_reference z y w Q ε P L
    hm hz hy hw hQ hmass hε hεm hL hlarge hsize hquartic hP
  exact (sub_le_sub_right (S.reference_le_macroMaximum hq hmq) _).trans hnear

/-- Additional explicit size thresholds place every coordinate strictly
inside its root or type window throughout the near-maximum strip. -/
theorem pointwise_strict_margins_near_maximum (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (w Q ε P : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ A, 0 ≤ y A) (hw : 0 ≤ w) (hQ : 0 ≤ Q)
    (hmass : rootMass z + (typeMass y + w) = 1) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hP : P ≤ S.cappedScore z y w Q ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P)
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    (∀ r, 15 / (16 * (Fintype.card Roots : ℝ)) < z r ∧
      z r < 17 / (16 * (Fintype.card Roots : ℝ))) ∧
    ∀ A, 7 / (16 * (Fintype.card Roots : ℝ)) < y A ∧
      y A < 9 / (16 * (Fintype.card Roots : ℝ)) := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hfine := S.fine_localization_near_maximum z y w Q ε P L
    hm hz hy hw hQ hmass hε hεm hL hlarge hsize hquartic hP hnear
  exact LocalizationCoordinates.pointwise_strict_margins z y w Q
    (S.localizationRadius L ε) (S.localizationBudget L ε) hq hm hy hw hQ hmass
    hfine.1 hfine.2 hrootSize htypeSize

/-- Every actual maximizing probability point lies in the strict windows.
The upper bound on ε supplies the proved zero-defect cap for its macro value. -/
theorem maximizer_strict_margins (S : ScalarData Roots Kinds Modules)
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
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    (∀ r, 15 / (16 * (Fintype.card Roots : ℝ)) < p (.inl r) ∧
      p (.inl r) < 17 / (16 * (Fintype.card Roots : ℝ))) ∧
    ∀ A, 7 / (16 * (Fintype.card Roots : ℝ)) < p (.inr A) ∧
      p (.inr A) < 9 / (16 * (Fintype.card Roots : ℝ)) := by
  have hmass : rootMass (fun r => p (.inl r)) +
      (typeMass (fun A => p (.inr A)) + 0) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type, add_zero] using hp.2
  have hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ S.jointPhi p := by
    rw [hmax]
    exact sub_le_self _ (by positivity)
  exact S.pointwise_strict_margins_near_maximum
    (fun r => p (.inl r)) (fun A => p (.inr A)) 0 0 ε (S.jointPhi p) L
    hm (fun r => hp.1 _) (fun A => hp.1 _) (by norm_num) (by norm_num) hmass
    hε hεm hL hlarge hsize hquartic
    (S.phi_le_cappedScore_zero _ _ ε (fun A => hp.1 _) hεupper) hnear hrootSize htypeSize

/-- In particular no coordinate of any actual macro maximizer vanishes. -/
theorem maximizer_positive (S : ScalarData Roots Kinds Modules)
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
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    ∀ a, 0 < p a := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  obtain ⟨hr, ht⟩ := S.maximizer_strict_margins p ε L hp hmax hm hε hεupper hεm hL
    hlarge hsize hquartic hrootSize htypeSize
  intro a
  cases a with
  | inl r => exact (by positivity : (0 : ℝ) < 15 / (16 * (Fintype.card Roots : ℝ))).trans (hr r).1
  | inr A => exact (by positivity : (0 : ℝ) < 7 / (16 * (Fintype.card Roots : ℝ))).trans (ht A).1

/-- An attained, positive, block-constant macro maximizer under the explicit
localization thresholds and the already proved block-averaging threshold. -/
theorem exists_positive_blockConstant_maximizer (S : ScalarData Roots Kinds Modules)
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
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    ∃ p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧ (∀ a, 0 < p a) ∧
      S.BlockConstant (fun r => p (.inl r)) ∧ S.jointPhi p = S.macroMaximum := by
  refine ⟨S.maximumWeights, S.maximumWeights_probability, ?_, ?_, rfl⟩
  · exact S.maximizer_positive S.maximumWeights ε L S.maximumWeights_probability rfl
      hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize
  · exact S.blockConstant_of_jointPhi_maximizer S.maximumWeights
      S.maximumWeights_probability hblocks S.jointPhi_le_macroMaximum

end TuranUniversality.StructuralThree.ScalarData
