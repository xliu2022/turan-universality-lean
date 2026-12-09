module

public import TuranUniversality.StructuralThree.FineLocalization
public import TuranUniversality.StructuralThree.MacroPolarization

@[expose] public section

/-!
# Localized macro windows and midpoint geometry

The proved strict localization windows lie in a coordinate box preserved by
midpoints. Probability, total mass, and root-block constancy are also preserved.
The final square-distance lemmas recover equality of the actual coordinate
functions, including on empty carriers.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted MacroPolarization

universe u v w

namespace MacroWindow

def InBox {Roots : Type u} {Kinds : Type v} (q : ℝ)
    (z : Roots → ℝ) (y : Kinds → ℝ) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 2 / q) ∧ (∀ A, 0 ≤ y A ∧ y A ≤ 1 / q)

/-- The strict localization windows fit inside the box used for curvature. -/
theorem of_strict_margins {Roots : Type u} {Kinds : Type v} (q : ℝ)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hq : 0 < q)
    (hz : ∀ i, 15 / (16 * q) < z i ∧ z i < 17 / (16 * q))
    (hy : ∀ A, 7 / (16 * q) < y A ∧ y A < 9 / (16 * q)) : InBox q z y := by
  have hroot : 17 / (16 * q) ≤ 2 / q := by
    apply (div_le_div_iff₀ (show 0 < 16 * q by positivity) hq).mpr
    nlinarith only [hq]
  have htype : 9 / (16 * q) ≤ 1 / q := by
    apply (div_le_div_iff₀ (show 0 < 16 * q by positivity) hq).mpr
    nlinarith only [hq]
  constructor
  · intro i
    exact ⟨(show 0 ≤ 15 / (16 * q) by positivity).trans (hz i).1.le, (hz i).2.le.trans hroot⟩
  · intro A
    exact ⟨(show 0 ≤ 7 / (16 * q) by positivity).trans (hy A).1.le, (hy A).2.le.trans htype⟩

/-- The actual coordinate box is closed under midpoints. -/
theorem box_midpoint {Roots : Type u} {Kinds : Type v} (q : ℝ)
    (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ)
    (h₀ : InBox q z₀ y₀) (h₁ : InBox q z₁ y₁) :
    InBox q (midpoint z₀ z₁) (midpoint y₀ y₁) := by
  constructor
  · intro i
    obtain ⟨h₀lo, h₀hi⟩ := h₀.1 i
    obtain ⟨h₁lo, h₁hi⟩ := h₁.1 i
    change 0 ≤ (z₀ i + z₁ i) / 2 ∧ (z₀ i + z₁ i) / 2 ≤ 2 / q
    constructor <;> linarith
  · intro A
    obtain ⟨h₀lo, h₀hi⟩ := h₀.2 A
    obtain ⟨h₁lo, h₁hi⟩ := h₁.2 A
    change 0 ≤ (y₀ A + y₁ A) / 2 ∧ (y₀ A + y₁ A) / 2 ≤ 1 / q
    constructor <;> linarith

theorem probability_midpoint {V : Type u} [Fintype V]
    (p₀ p₁ : V → ℝ) (h₀ : ProbabilityWeights p₀) (h₁ : ProbabilityWeights p₁) :
    ProbabilityWeights (midpoint p₀ p₁) := by
  constructor
  · intro a
    exact div_nonneg (add_nonneg (h₀.1 a) (h₁.1 a)) (by norm_num)
  · simp only [MacroPolarization.midpoint, ← Finset.sum_div, Finset.sum_add_distrib, h₀.2, h₁.2]
    norm_num

theorem mass_midpoint {Roots : Type u} {Kinds : Type v} [Fintype Roots] [Fintype Kinds]
    (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ)
    (h₀ : rootMass z₀ + typeMass y₀ = 1) (h₁ : rootMass z₁ + typeMass y₁ = 1) :
    rootMass (midpoint z₀ z₁) + typeMass (midpoint y₀ y₁) = 1 := by
  have hz : rootMass (midpoint z₀ z₁) = (rootMass z₀ + rootMass z₁) / 2 :=
    typeMass_midpoint z₀ z₁
  rw [hz, typeMass_midpoint]
  linarith

/-- Vanishing squared direction means equality of the two actual functions. -/
theorem direction_sq_eq_zero_iff {V : Type u} [Fintype V] (x₀ x₁ : V → ℝ) :
    (∑ i, (direction x₀ x₁ i) ^ 2) = 0 ↔ x₀ = x₁ := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset V)) => sq_nonneg (direction x₀ x₁ i))).mp h
    funext i
    have hi := (sq_eq_zero_iff).mp (hz i (Finset.mem_univ i))
    exact (sub_eq_zero.mp hi).symm
  · rintro rfl
    simp only [direction, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]

/-- The sum of root and type squared directions vanishes exactly at equal endpoints. -/
theorem direction_sq_add_eq_zero_iff {Roots : Type u} {Kinds : Type v}
    [Fintype Roots] [Fintype Kinds] (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ) :
    (∑ i, (direction z₀ z₁ i) ^ 2) + (∑ A, (direction y₀ y₁ A) ^ 2) = 0 ↔
      z₀ = z₁ ∧ y₀ = y₁ := by
  have hZ : 0 ≤ ∑ i, (direction z₀ z₁ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ ∑ A, (direction y₀ y₁ A) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h
    exact ⟨(direction_sq_eq_zero_iff z₀ z₁).mp (by linarith),
      (direction_sq_eq_zero_iff y₀ y₁).mp (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [direction, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]

end MacroWindow

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds]

theorem blockConstant_midpoint (S : ScalarData Roots Kinds Modules) (z₀ z₁ : Roots → ℝ)
    (h₀ : S.BlockConstant z₀) (h₁ : S.BlockConstant z₁) :
    S.BlockConstant (midpoint z₀ z₁) := by
  intro i j hij
  simp only [MacroPolarization.midpoint, h₀ i j hij, h₁ i j hij]

variable [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- Every actual macro maximizer belongs to the proved curvature box. -/
theorem maximizer_inBox (S : ScalarData Roots Kinds Modules)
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
    MacroWindow.InBox (Fintype.card Roots : ℝ) (fun r => p (.inl r)) (fun A => p (.inr A)) := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  obtain ⟨hz, hy⟩ := S.maximizer_strict_margins p ε L hp hmax hm hε hεupper hεm hL
    hlarge hsize hquartic hrootSize htypeSize
  exact MacroWindow.of_strict_margins (Fintype.card Roots : ℝ) _ _ hqpos hz hy

end ScalarData

end TuranUniversality.StructuralThree
