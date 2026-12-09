module

public import TuranUniversality.Hypergraph.Polynomial

@[expose] public section

/-! # The exact gain in a decorated random merge

An active position of mass `a` absorbs a position of mass `b` with
probability `a / (a + b)`; otherwise the active decoration disappears.
These identities use the unordered inner coefficient. They need only the
coefficient of the fixed decoration, rather than a bound on every weighting
of its underlying graph.
-/

namespace TuranUniversality.StructuralThree.RandomMergeArithmetic

theorem probability_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a / (a + b) := div_nonneg ha (add_nonneg ha hb)

theorem probability_le_one {a b : ℝ} (hb : 0 ≤ b)
    (hs : 0 < a + b) : a / (a + b) ≤ 1 := by
  exact (div_le_one hs).2 (le_add_of_nonneg_right hb)

theorem complementary_probability {a b : ℝ} (hs : a + b ≠ 0) :
    1 - a / (a + b) = b / (a + b) := by
  field_simp [hs]
  ring

/-- Exact increase, including the cross term which forces active adjacency. -/
theorem active_cubic_identity (a b κ : ℝ) :
    a / (a + b) * (κ * (a + b) ^ 3) =
      κ * a ^ 3 + κ * a * b * (2 * a + b) := by
  field_simp
  ring

theorem active_cubic_nondecreasing {a b κ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hκ : 0 ≤ κ) :
    κ * a ^ 3 ≤ a / (a + b) * (κ * (a + b) ^ 3) := by
  rw [active_cubic_identity]
  have : 0 ≤ κ * a * b * (2 * a + b) := by positivity
  linarith

theorem active_gain_pos {a b κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ) :
    0 < κ * a * b * (2 * a + b) := by positivity

theorem active_gain_eq_zero_iff {a b κ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hκ : 0 < κ) :
    κ * a * b * (2 * a + b) = 0 ↔ b = 0 := by
  constructor
  · intro h
    by_contra hne
    exact (ne_of_gt (active_gain_pos ha (lt_of_le_of_ne hb (Ne.symm hne)) hκ)) h
  · rintro rfl
    ring

/-- Increasing the coefficient and then merging separates into two gains. -/
theorem upgraded_active_identity (a b κ ℓ : ℝ) :
    a / (a + b) * (ℓ * (a + b) ^ 3) - κ * a ^ 3 =
      (ℓ - κ) * a ^ 3 + ℓ * a * b * (2 * a + b) := by
  rw [active_cubic_identity]
  ring

theorem upgraded_gain_nonneg {a b κ ℓ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hℓ : 0 ≤ ℓ) (hκ : κ ≤ ℓ) :
    0 ≤ (ℓ - κ) * a ^ 3 + ℓ * a * b * (2 * a + b) := by
  have : 0 ≤ ℓ - κ := sub_nonneg.mpr hκ
  positivity

/-- An extremizer cannot lose coefficient or have a positive exterior
nonneighbor when this actual active-first merge is available. -/
theorem upgraded_gain_eq_zero_iff {a b κ ℓ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ) :
    (ℓ - κ) * a ^ 3 + ℓ * a * b * (2 * a + b) = 0 ↔ κ = ℓ ∧ b = 0 := by
  constructor
  · intro h
    have hfirst : 0 ≤ (ℓ - κ) * a ^ 3 := mul_nonneg (sub_nonneg.mpr hκ) (by positivity)
    have hsecond : 0 ≤ ℓ * a * b * (2 * a + b) := by positivity
    have hz : ℓ * a * b * (2 * a + b) = 0 := by linarith
    have hb0 := (active_gain_eq_zero_iff ha hb hℓ).mp hz
    refine ⟨?_, hb0⟩
    have hprod : (ℓ - κ) * a ^ 3 = 0 := by linarith
    have : ℓ - κ = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt (by positivity))
    linarith
  · rintro ⟨rfl, rfl⟩
    ring

/-- Finite-deficit form of coefficient saturation and active adjacency. -/
theorem upgraded_gain_quantitative {a b κ ℓ δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hgain : (ℓ - κ) * a ^ 3 + ℓ * a * b * (2 * a + b) ≤ δ) :
    ℓ - κ ≤ δ / a ^ 3 ∧ b ≤ δ / (2 * ℓ * a ^ 2) := by
  have hfirst : 0 ≤ (ℓ - κ) * a ^ 3 := mul_nonneg (sub_nonneg.mpr hκ) (by positivity)
  have hsecond : 0 ≤ ℓ * a * b * (2 * a + b) := by positivity
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < a ^ 3)).2
    linarith
  · apply (le_div_iff₀ (by positivity : 0 < 2 * ℓ * a ^ 2)).2
    have hsq : 0 ≤ ℓ * a * b ^ 2 := by positivity
    nlinarith

end TuranUniversality.StructuralThree.RandomMergeArithmetic
