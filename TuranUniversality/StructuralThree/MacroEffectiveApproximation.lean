module

public import TuranUniversality.StructuralThree.MacroGridApproximation
public import TuranUniversality.StructuralThree.PrecisionBudget
public import TuranUniversality.StructuralThree.MacroStability

@[expose] public section

/-! # Executable macro approximations with prescribed dyadic error

All output functions below use only finite input data, rational arithmetic,
and the natural precision parameter. They do not inspect the real maximum,
the maximizing weights, or the real localization parameter. Correctness
uses the previously proved localization and quantitative stability theorem.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- A denominator computed from the actual score data and the requested precision. -/
def approximationDenominator (S : ScalarData Roots Kinds Modules) (k : ℕ) : ℕ :=
  PrecisionBudget.denominator S.phiTerms.lipschitzConstant (Fintype.card Roots) k

/-- The rational probability weighting returned at requested precision `2⁻ᵏ`. -/
def approximateWeights (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) : Roots ⊕ Kinds → ℚ :=
  S.averagedGridWeights verts cover a₀ (S.approximationDenominator k)

/-- A rational lower approximation to the actual macro maximum. -/
def approximateValue (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) : ℚ :=
  S.gridValue verts cover a₀ (S.approximationDenominator k)

/-- A rational interval enclosing the macro maximum. -/
def approximateValueInterval (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) : ℚ × ℚ :=
  (S.approximateValue verts cover a₀ k,
    S.approximateValue verts cover a₀ k +
      S.phiTerms.lipschitzConstant / S.approximationDenominator k)

/-- The corresponding rational interval for the normalization factor six. -/
def approximateNormalizedValueInterval (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) : ℚ × ℚ :=
  let I := S.approximateValueInterval verts cover a₀ k
  (6 * I.1, 6 * I.2)

theorem approximationDenominator_pos (S : ScalarData Roots Kinds Modules) (k : ℕ) :
    0 < S.approximationDenominator k :=
  PrecisionBudget.denominator_pos _ _ _

theorem approximateWeights_probability (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) :
    ProbabilityWeights (fun a => (S.approximateWeights verts cover a₀ k a : ℝ)) :=
  S.averagedGridWeights_probability verts cover a₀ _ (S.approximationDenominator_pos k)

theorem approximateWeights_blockConstant (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) :
    S.BlockConstant (fun r => (S.approximateWeights verts cover a₀ k (.inl r) : ℝ)) :=
  S.averagedGridWeights_blockConstant verts cover a₀ _

theorem approximateValue_cast (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) :
    (S.approximateValue verts cover a₀ k : ℝ) =
      S.jointPhi (fun a => (S.approximateWeights verts cover a₀ k a : ℝ)) :=
  S.gridValue_cast verts cover a₀ _

variable [Nonempty (Roots ⊕ Kinds)]

/-- The value interval is certified and has width at most the requested error.
This value assertion only needs the root-averaging hypothesis, not uniqueness. -/
theorem approximateValueInterval_spec (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    ((S.approximateValueInterval verts cover a₀ k).1 : ℝ) ≤ S.macroMaximum ∧
      S.macroMaximum ≤ ((S.approximateValueInterval verts cover a₀ k).2 : ℝ) ∧
      ((S.approximateValueInterval verts cover a₀ k).2 : ℝ) -
        ((S.approximateValueInterval verts cover a₀ k).1 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
  have h := S.gridValue_error verts cover a₀ _ (S.approximationDenominator_pos k) hblocks
  have hdy := PrecisionBudget.ratio_le_dyadic S.phiTerms.lipschitzConstant
    (Fintype.card Roots) k S.phiTerms.lipschitzConstant_nonneg
  change 0 ≤ S.macroMaximum - (S.approximateValue verts cover a₀ k : ℝ) ∧
    S.macroMaximum - (S.approximateValue verts cover a₀ k : ℝ) ≤
      (S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k at h
  change (S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k ≤ _ at hdy
  simp only [approximateValueInterval, Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
  exact ⟨by linarith [h.1], by linarith [h.2], by linarith⟩

/-- Multiplying the certified value interval by six preserves the requested
dyadic width, thanks to the same explicitly computed denominator. -/
theorem approximateNormalizedValueInterval_spec (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    ((S.approximateNormalizedValueInterval verts cover a₀ k).1 : ℝ) ≤ 6 * S.macroMaximum ∧
      6 * S.macroMaximum ≤ ((S.approximateNormalizedValueInterval verts cover a₀ k).2 : ℝ) ∧
      ((S.approximateNormalizedValueInterval verts cover a₀ k).2 : ℝ) -
        ((S.approximateNormalizedValueInterval verts cover a₀ k).1 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
  have h := S.approximateValueInterval_spec verts cover a₀ k hblocks
  have hw := PrecisionBudget.six_ratio_le_dyadic S.phiTerms.lipschitzConstant
    (Fintype.card Roots) k S.phiTerms.lipschitzConstant_nonneg
  change 6 * ((S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k) ≤ _ at hw
  simp only [approximateNormalizedValueInterval, Rat.cast_mul, Rat.cast_ofNat]
  refine ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num),
    mul_le_mul_of_nonneg_left h.2.1 (by norm_num), ?_⟩
  simp only [approximateValueInterval, Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
  linarith

theorem approximateValue_error (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    |S.macroMaximum - (S.approximateValue verts cover a₀ k : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
  have h := S.gridValue_error verts cover a₀ _ (S.approximationDenominator_pos k) hblocks
  change 0 ≤ S.macroMaximum - (S.approximateValue verts cover a₀ k : ℝ) ∧
    S.macroMaximum - (S.approximateValue verts cover a₀ k : ℝ) ≤
      (S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k at h
  rw [abs_of_nonneg h.1]
  exact h.2.trans (PrecisionBudget.ratio_le_dyadic _ _ _ S.phiTerms.lipschitzConstant_nonneg)

/-- The actual executable weighting approximates every coordinate of the
actual optimizer to prescribed dyadic error at the established thresholds. -/
theorem approximateWeights_coordinate_error (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (k : ℕ) (ε : ℝ) (L : ℕ)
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
    ∀ a, |S.maximumWeights a - (S.approximateWeights verts cover a₀ k a : ℝ)| ≤
      1 / (2 : ℝ) ^ k := by
  let p : Roots ⊕ Kinds → ℝ := fun a => (S.approximateWeights verts cover a₀ k a : ℝ)
  have hp : ProbabilityWeights p := S.approximateWeights_probability verts cover a₀ k
  have hz : S.BlockConstant (fun r => p (.inl r)) :=
    S.approximateWeights_blockConstant verts cover a₀ k
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    have hmnonneg : (0 : ℝ) ≤ Fintype.card Kinds := Nat.cast_nonneg _
    linarith
  have hq : 0 < Fintype.card Roots := by exact_mod_cast hqpos
  have hgap := S.averagedGridWeights_error verts cover a₀ _
    (S.approximationDenominator_pos k) hblocks
  change 0 ≤ S.macroMaximum - S.jointPhi p ∧ S.macroMaximum - S.jointPhi p ≤
    (S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k at hgap
  have hroot := PrecisionBudget.ratio_le_root_cube S.phiTerms.lipschitzConstant
    (Fintype.card Roots) k S.phiTerms.lipschitzConstant_nonneg hq
  have hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ S.jointPhi p := by
    have hh := hgap.2.trans hroot
    linarith
  have hdist := S.distance_sq_le_gap_near_maximum p ε L hp hz hnear
    hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize hblocks hbase hcorr
  have hsum : (∑ a, (S.maximumWeights a - p a) ^ 2) ≤
      8 * ((S.phiTerms.lipschitzConstant : ℝ) / S.approximationDenominator k) := by
    rw [Fintype.sum_sum_type]
    exact hdist.trans (mul_le_mul_of_nonneg_left hgap.2 (by norm_num))
  intro a
  apply PrecisionBudget.coordinate_error_le S.phiTerms.lipschitzConstant
    (Fintype.card Roots) k S.phiTerms.lipschitzConstant_nonneg
  exact (Finset.single_le_sum (fun b _ => sq_nonneg (S.maximumWeights b - p b))
    (Finset.mem_univ a)).trans hsum

end TuranUniversality.StructuralThree.ScalarData
