module

public import TuranUniversality.StructuralThree.MacroCurvature
public import TuranUniversality.StructuralThree.MacroWindow

@[expose] public section

/-! # Uniqueness of the actual positive macro maximizer

The exact midpoint identity and the proved negative variation give a
quantitative increase between distinct points in the localized box. Every
global maximizer belongs to that box by fine localization, and is block
constant by actual root averaging. This excludes two distinct maximizers.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- A quantitative midpoint gain for the actual macro polynomial on the
block-constant probability hyperplane inside the coordinate box. -/
theorem phi_midpoint_gain (S : ScalarData Roots Kinds Modules)
    (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hz₀ : S.BlockConstant z₀) (hz₁ : S.BlockConstant z₁)
    (hm₀ : rootMass z₀ + typeMass y₀ = 1) (hm₁ : rootMass z₁ + typeMass y₁ = 1)
    (hb₀ : MacroWindow.InBox (Fintype.card Roots : ℝ) z₀ y₀)
    (hb₁ : MacroWindow.InBox (Fintype.card Roots : ℝ) z₁ y₁)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    (S.phi z₀ y₀ + S.phi z₁ y₁) / 2 +
      ((∑ A, (MacroPolarization.direction y₀ y₁ A) ^ 2) +
        ∑ i, (MacroPolarization.direction z₀ z₁ i) ^ 2) / 16 ≤
      S.phi (MacroPolarization.midpoint z₀ z₁) (MacroPolarization.midpoint y₀ y₁) := by
  have hb := MacroWindow.box_midpoint (Fintype.card Roots : ℝ) z₀ z₁ y₀ y₁ hb₀ hb₁
  have hm := MacroWindow.mass_midpoint z₀ z₁ y₀ y₁ hm₀ hm₁
  have hv : 0 ≤ typeMass (MacroPolarization.midpoint y₀ y₁) :=
    Finset.sum_nonneg fun A _ => (hb.2 A).1
  have hs : rootMass (MacroPolarization.midpoint z₀ z₁) ≤ 1 := by linarith
  have hc := S.macroSecondVariation_le
    (MacroPolarization.midpoint z₀ z₁) (MacroPolarization.midpoint y₀ y₁)
    (MacroPolarization.direction z₀ z₁) (MacroPolarization.direction y₀ y₁) L hq
    (fun i => (hb.1 i).1) (fun i => (hb.1 i).2)
    (fun A => (hb.2 A).1) (fun A => (hb.2 A).2) hs hL hbase hcorr
  have hi := S.phi_midpoint_identity z₀ z₁ y₀ y₁ hz₀ hz₁ hm₀ hm₁
  linarith only [hc, hi]

variable [Nonempty (Roots ⊕ Kinds)]

/-- Attaining the actual maximum implies block constancy by the previously
proved averaging theorem. -/
theorem blockConstant_of_eq_macroMaximum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : ProbabilityWeights p)
    (hmax : S.jointPhi p = S.macroMaximum)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    S.BlockConstant (fun r => p (.inl r)) := by
  apply S.blockConstant_of_jointPhi_maximizer p hp hblocks
  intro p' hp'
  rw [hmax]
  exact S.jointPhi_le_macroMaximum p' hp'

/-- Two actual maximizing probability points in the box coincide. This
theorem uses the proved midpoint gain, without a concavity assumption. -/
theorem maximizers_eq_of_inBox (S : ScalarData Roots Kinds Modules)
    (p₀ p₁ : Roots ⊕ Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hp₀ : ProbabilityWeights p₀) (hp₁ : ProbabilityWeights p₁)
    (hmax₀ : S.jointPhi p₀ = S.macroMaximum) (hmax₁ : S.jointPhi p₁ = S.macroMaximum)
    (hz₀ : S.BlockConstant (fun r => p₀ (.inl r)))
    (hz₁ : S.BlockConstant (fun r => p₁ (.inl r)))
    (hb₀ : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => p₀ (.inl r)) (fun A => p₀ (.inr A)))
    (hb₁ : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => p₁ (.inl r)) (fun A => p₁ (.inr A)))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) : p₀ = p₁ := by
  let z₀ : Roots → ℝ := fun r => p₀ (.inl r)
  let z₁ : Roots → ℝ := fun r => p₁ (.inl r)
  let y₀ : Kinds → ℝ := fun A => p₀ (.inr A)
  let y₁ : Kinds → ℝ := fun A => p₁ (.inr A)
  have hm₀ : rootMass z₀ + typeMass y₀ = 1 := by
    simpa only [z₀, y₀, rootMass, typeMass, Fintype.sum_sum_type] using hp₀.2
  have hm₁ : rootMass z₁ + typeMass y₁ = 1 := by
    simpa only [z₁, y₁, rootMass, typeMass, Fintype.sum_sum_type] using hp₁.2
  have hgain := S.phi_midpoint_gain z₀ z₁ y₀ y₁ L hq hz₀ hz₁ hm₀ hm₁ hb₀ hb₁ hL hbase hcorr
  have hmid := S.jointPhi_le_macroMaximum (MacroPolarization.midpoint p₀ p₁)
    (MacroWindow.probability_midpoint p₀ p₁ hp₀ hp₁)
  change S.phi (MacroPolarization.midpoint z₀ z₁) (MacroPolarization.midpoint y₀ y₁) ≤
    S.macroMaximum at hmid
  change S.phi z₀ y₀ = S.macroMaximum at hmax₀
  change S.phi z₁ y₁ = S.macroMaximum at hmax₁
  have hZ : 0 ≤ ∑ i, (MacroPolarization.direction z₀ z₁ i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hY : 0 ≤ ∑ A, (MacroPolarization.direction y₀ y₁ A) ^ 2 :=
    Finset.sum_nonneg fun A _ => sq_nonneg _
  have hzero : (∑ i, (MacroPolarization.direction z₀ z₁ i) ^ 2) +
      (∑ A, (MacroPolarization.direction y₀ y₁ A) ^ 2) = 0 := by linarith
  obtain ⟨hz, hy⟩ := (MacroWindow.direction_sq_add_eq_zero_iff z₀ z₁ y₀ y₁).mp hzero
  funext a
  cases a with
  | inl r => exact congrFun hz r
  | inr A => exact congrFun hy A

/-- All actual global macro maximizers are equal under explicit localization,
averaging, and curvature thresholds. The box is deduced, not assumed. -/
theorem maximizers_eq (S : ScalarData Roots Kinds Modules)
    (p₀ p₁ : Roots ⊕ Kinds → ℝ) (ε : ℝ) (L : ℕ)
    (hp₀ : ProbabilityWeights p₀) (hp₁ : ProbabilityWeights p₁)
    (hmax₀ : S.jointPhi p₀ = S.macroMaximum) (hmax₁ : S.jointPhi p₁ = S.macroMaximum)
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
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) : p₀ = p₁ := by
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    have hmpos : (0 : ℝ) ≤ Fintype.card Kinds := Nat.cast_nonneg _
    linarith
  have hq : 0 < Fintype.card Roots := by exact_mod_cast hqpos
  exact S.maximizers_eq_of_inBox p₀ p₁ L hq hp₀ hp₁ hmax₀ hmax₁
    (S.blockConstant_of_eq_macroMaximum p₀ hp₀ hmax₀ hblocks)
    (S.blockConstant_of_eq_macroMaximum p₁ hp₁ hmax₁ hblocks)
    (S.maximizer_inBox p₀ ε L hp₀ hmax₀ hm hε hεupper hεm hL
      hlarge hsize hquartic hrootSize htypeSize)
    (S.maximizer_inBox p₁ ε L hp₁ hmax₁ hm hε hεupper hεm hL
      hlarge hsize hquartic hrootSize htypeSize)
    hL hbase hcorr

/-- The actual macro polynomial has exactly one maximizing probability
weighting. Existence comes from compactness, uniqueness from the proved gain. -/
theorem existsUnique_phi_maximizer (S : ScalarData Roots Kinds Modules)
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
    ∃! p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧ S.jointPhi p = S.macroMaximum := by
  refine ⟨S.maximumWeights, ⟨S.maximumWeights_probability, rfl⟩, ?_⟩
  intro p hp
  exact S.maximizers_eq p S.maximumWeights ε L hp.1 S.maximumWeights_probability hp.2 rfl
    hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize hblocks hbase hcorr

/-- The unique actual macro maximizer is positive and block constant. -/
theorem existsUnique_positive_phi_maximizer (S : ScalarData Roots Kinds Modules)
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
    ∃! p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧ S.jointPhi p = S.macroMaximum ∧
      (∀ a, 0 < p a) ∧ S.BlockConstant (fun r => p (.inl r)) := by
  refine ⟨S.maximumWeights, ⟨S.maximumWeights_probability, rfl, ?_, ?_⟩, ?_⟩
  · exact S.maximizer_positive S.maximumWeights ε L S.maximumWeights_probability rfl
      hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize
  · exact S.blockConstant_of_eq_macroMaximum S.maximumWeights S.maximumWeights_probability rfl hblocks
  · intro p hp
    exact S.maximizers_eq p S.maximumWeights ε L hp.1 S.maximumWeights_probability hp.2.1 rfl
      hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize hblocks hbase hcorr

end TuranUniversality.StructuralThree.ScalarData
