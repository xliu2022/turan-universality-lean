module

public import TuranUniversality.Structural.OuterConvergence

@[expose] public section

/-! # Suspension mass convergence from scalar near-optimality

Split the total data mass into three equal slots and apply the existing
unique AM--GM optimizer on the finite simplex. The scalar defect argument
is also reused: the inner deficit is `b - inner`, and its nonnegativity
follows from the actual inner upper bound. No sign condition on `inner`
or on the observed values is required.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension.MassConvergence

abbrev Slot (s : ℕ) := Fin s ⊕ Fin 3

@[simp] theorem slot_card (s : ℕ) : Fintype.card (Slot s) = s + 3 := by
  simp [Slot]

/-- The optimal suspension mass factor, before multiplying by the inner cap. -/
noncomputable def cap (s : ℕ) : ℝ := 27 / (s + 3 : ℝ) ^ (s + 3)

theorem cap_pos (s : ℕ) : 0 < cap s := by
  unfold cap
  positivity

theorem cap_nonneg (s : ℕ) : 0 ≤ cap s := (cap_pos s).le

theorem cap_mul_nonneg (s : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ cap s * b :=
  mul_nonneg (cap_nonneg s) hb

theorem cap_mul_pos (s : ℕ) {b : ℝ} (hb : 0 < b) : 0 < cap s * b :=
  mul_pos (cap_pos s) hb

theorem cap_eq_product (s : ℕ) :
    cap s = 27 * ((s + 3 : ℝ)⁻¹) ^ (s + 3) := by
  unfold cap
  rw [inv_pow]
  ring

noncomputable def factor {s : ℕ} (y : Fin s → ℝ) (t : ℝ) : ℝ :=
  t ^ 3 * ∏ i, y i

noncomputable def massVector {s : ℕ} (y : Fin s → ℝ) (t : ℝ) : Slot s → ℝ :=
  Sum.elim y (fun _ => t / 3)

theorem factor_nonneg {s : ℕ} (y : Fin s → ℝ) (t : ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) : 0 ≤ factor y t :=
  mul_nonneg (pow_nonneg ht 3) (Finset.prod_nonneg (fun i _ => hy i))

theorem factor_le_cap {s : ℕ} (y : Fin s → ℝ) (t : ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) (htotal : t + ∑ i, y i = 1) :
    factor y t ≤ cap s := by
  simpa only [factor, cap, Fintype.card_fin] using
    suspension_mass_bound t y ht hy htotal

theorem massVector_probability {s : ℕ} (y : Fin s → ℝ) (t : ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) (htotal : t + ∑ i, y i = 1) :
    ProbabilityWeights (massVector y t) := by
  refine ⟨?_, ?_⟩
  · intro j
    cases j with
    | inl i => exact hy i
    | inr i => exact div_nonneg ht (by norm_num)
  · simp only [massVector, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    linarith

theorem factor_product {s : ℕ} (y : Fin s → ℝ) (t : ℝ) :
    factor y t = 27 * ∏ j, massVector y t j := by
  simp only [massVector, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold factor
  ring

/-- Near-optimal suspension factors force the full vector of root and
three equal data-slot masses to converge to the uniform vector. -/
theorem massVector_tendsto {I : Type*} {l : Filter I} {s : ℕ}
    (y : I → Fin s → ℝ) (t : I → ℝ)
    (hy : ∀ n i, 0 ≤ y n i) (ht : ∀ n, 0 ≤ t n)
    (htotal : ∀ n, t n + ∑ i, y n i = 1)
    (hfactor : Tendsto (fun n => factor (y n) (t n)) l (𝓝 (cap s))) :
    Tendsto (fun n => massVector (y n) (t n)) l
      (𝓝 (fun _ : Slot s => (s + 3 : ℝ)⁻¹)) := by
  let : Nonempty (Slot s) := ⟨.inr 0⟩
  have hp : Tendsto (fun n => ∏ j, massVector (y n) (t n) j) l
      (𝓝 (((s + 3 : ℝ)⁻¹) ^ (s + 3))) := by
    have hd := hfactor.div_const 27
    simpa only [factor_product, cap_eq_product,
      mul_div_cancel_left₀ _ (by norm_num : (27 : ℝ) ≠ 0)] using hd
  simpa only [slot_card, Nat.cast_add, Nat.cast_ofNat] using
    Structural.probability_product_tendsto
      (fun n => massVector (y n) (t n))
      (fun n => massVector_probability (y n) (t n) (hy n) (ht n) (htotal n))
      (by simpa only [slot_card, Nat.cast_add, Nat.cast_ofNat] using hp)

/-- Each root receives asymptotic mass `1/(s+3)` and the data class receives
mass `3/(s+3)`. This also covers `s = 0`. -/
theorem mass_limits {I : Type*} {l : Filter I} {s : ℕ}
    (y : I → Fin s → ℝ) (t : I → ℝ)
    (hy : ∀ n i, 0 ≤ y n i) (ht : ∀ n, 0 ≤ t n)
    (htotal : ∀ n, t n + ∑ i, y n i = 1)
    (hfactor : Tendsto (fun n => factor (y n) (t n)) l (𝓝 (cap s))) :
    (∀ i, Tendsto (fun n => y n i) l (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto t l (𝓝 (3 / (s + 3 : ℝ))) := by
  have hc := tendsto_pi_nhds.mp (massVector_tendsto y t hy ht htotal hfactor)
  refine ⟨?_, ?_⟩
  · intro i
    simpa only [massVector, Sum.elim_inl, one_div] using hc (.inl i)
  · have h := (hc (.inr 0)).const_mul 3
    have he : t = (fun n => 3 * massVector (y n) (t n) (.inr 0)) := by
      funext n
      dsimp [massVector]
      ring
    rw [he]
    simpa only [div_eq_mul_inv] using h

/-- The old scalar erasure theorem applies with inner deficit `b - inner`.
It supplies both the optimal mass factor and the true inner limit. -/
theorem factor_and_inner_tendsto {I : Type*} {l : Filter I} {s : ℕ}
    (y : I → Fin s → ℝ) (t inner observed : I → ℝ)
    {b : ℝ} (hb : 0 < b)
    (hy : ∀ n i, 0 ≤ y n i) (ht : ∀ n, 0 ≤ t n)
    (htotal : ∀ n, t n + ∑ i, y n i = 1)
    (hinner : ∀ n, inner n ≤ b)
    (hbound : ∀ n, observed n ≤ factor (y n) (t n) * inner n)
    (hlim : Tendsto observed l (𝓝 (cap s * b))) :
    Tendsto (fun n => factor (y n) (t n)) l (𝓝 (cap s)) ∧
      Tendsto inner l (𝓝 b) := by
  have hv (n : I) : observed n ≤ factor (y n) (t n) * (b - 1 * (b - inner n)) := by
    calc
      observed n ≤ factor (y n) (t n) * inner n := hbound n
      _ = factor (y n) (t n) * (b - 1 * (b - inner n)) := by ring
  have h := Structural.OuterWeights.factor_erasure_tendsto
    (cap s) b 1 (cap_pos s) hb (by norm_num)
    (fun n => factor (y n) (t n)) (fun n => b - inner n) observed
    (fun n => factor_nonneg (y n) (t n) (hy n) (ht n))
    (fun n => factor_le_cap (y n) (t n) (hy n) (ht n) (htotal n))
    (fun n => sub_nonneg.mpr (hinner n)) hv hlim
  refine ⟨h.1, ?_⟩
  simpa only [sub_sub_cancel, sub_zero] using h.2.const_sub b

/-- Scalar near-optimality yields all root/data proportions, inner
optimality, and vanishing completion loss, without additional hypotheses. -/
theorem near_optimal_limits {I : Type*} {l : Filter I} {s : ℕ}
    (y : I → Fin s → ℝ) (t inner observed : I → ℝ)
    {b : ℝ} (hb : 0 < b)
    (hy : ∀ n i, 0 ≤ y n i) (ht : ∀ n, 0 ≤ t n)
    (htotal : ∀ n, t n + ∑ i, y n i = 1)
    (hinner : ∀ n, inner n ≤ b)
    (hbound : ∀ n, observed n ≤ factor (y n) (t n) * inner n)
    (hlim : Tendsto observed l (𝓝 (cap s * b))) :
    (∀ i, Tendsto (fun n => y n i) l (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto t l (𝓝 (3 / (s + 3 : ℝ))) ∧
      Tendsto inner l (𝓝 b) ∧
      Tendsto (fun n => factor (y n) (t n) * inner n - observed n) l (𝓝 0) := by
  obtain ⟨hfactor, hinnerlim⟩ :=
    factor_and_inner_tendsto y t inner observed hb hy ht htotal hinner hbound hlim
  obtain ⟨hroots, hdata⟩ := mass_limits y t hy ht htotal hfactor
  refine ⟨hroots, hdata, hinnerlim, ?_⟩
  simpa only [sub_self] using (hfactor.mul hinnerlim).sub hlim

end TuranUniversality.StructuralSuspension.MassConvergence
