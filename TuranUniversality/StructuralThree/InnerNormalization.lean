module

public import TuranUniversality.Density.CliqueBound
public import TuranUniversality.Hypergraph.Lagrangian

/-! # Normalizing the actual inner payload

The graph remains on its actual finite carrier.  We restrict its vertex weights
to the specified finite support and divide by that support's mass, extending by
zero outside it.  At positive mass these are genuine probability weights.
For positive uniformity, zero support mass makes every supported edge product
zero, so the exact mass factorization also holds in that case.

The project's Lagrangian includes the factorial normalization.  Consequently
the coefficient of a three-uniform payload is bounded by `J.lagrangian / 6`.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree

open scoped BigOperators

universe u

variable {Data : Type u} [DecidableEq Data] [Fintype Data] {r : ℕ}

noncomputable def innerMass (U : Finset Data) (x : Data → ℝ) : ℝ := ∑ v ∈ U, x v

/-- Normalized weights on the actual carrier, with zero extension off `U`. -/
noncomputable def innerWeights (U : Finset Data) (x : Data → ℝ) (v : Data) : ℝ :=
  (if v ∈ U then x v else 0) / innerMass U x

/-- The coefficient is the actual edge polynomial at the normalized weights. -/
noncomputable def innerCoefficient (J : RGraph Data r) (U : Finset Data)
    (x : Data → ℝ) : ℝ := J.edgePolynomial (innerWeights U x)

omit [DecidableEq Data] [Fintype Data] in
theorem innerMass_nonneg (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) : 0 ≤ innerMass U x :=
  Finset.sum_nonneg hx

omit [Fintype Data] in
theorem innerWeights_nonneg (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) : ∀ v, 0 ≤ innerWeights U x v := by
  intro v
  apply div_nonneg _ (innerMass_nonneg U x hx)
  split_ifs with hv
  · exact hx v hv
  · rfl

omit [Fintype Data] in
theorem innerWeights_zero_off (U : Finset Data) (x : Data → ℝ)
    {v : Data} (hv : v ∉ U) : innerWeights U x v = 0 := by
  simp [innerWeights, hv]

theorem innerWeights_probability (U : Finset Data) (x : Data → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : 0 < innerMass U x) :
    ProbabilityWeights (innerWeights U x) := by
  refine ⟨innerWeights_nonneg U x hx, ?_⟩
  unfold innerWeights
  rw [← Finset.sum_div]
  have hsum : (∑ v, if v ∈ U then x v else 0) = innerMass U x := by
    simp [innerMass]
  rw [hsum, div_self (ne_of_gt ha)]

omit [Fintype Data] in
/-- Restricting weights to an actual edge support preserves every edge product. -/
theorem edgePolynomial_restrict_inner (J : RGraph Data r) (U : Finset Data)
    (hU : ∀ e ∈ J.edges, e ⊆ U) (x : Data → ℝ) :
    J.edgePolynomial (fun v => if v ∈ U then x v else 0) = J.edgePolynomial x := by
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro v hv
  simp [hU e he hv]

theorem edgePolynomial_innerWeights (J : RGraph Data r) (U : Finset Data)
    (hU : ∀ e ∈ J.edges, e ⊆ U) (x : Data → ℝ) :
    J.edgePolynomial (innerWeights U x) = J.edgePolynomial x / (innerMass U x) ^ r := by
  unfold innerWeights
  rw [J.edgePolynomial_div, edgePolynomial_restrict_inner J U hU x]

theorem edgePolynomial_eq_innerCoefficient_mul_of_ne_zero
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (ha : innerMass U x ≠ 0) :
    J.edgePolynomial x = innerCoefficient J U x * (innerMass U x) ^ r := by
  unfold innerCoefficient
  rw [edgePolynomial_innerWeights J U hU x, div_mul_cancel₀ _ (pow_ne_zero _ ha)]

omit [Fintype Data] in
theorem edgePolynomial_eq_zero_of_innerMass_zero
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hr : 0 < r)
    (ha : innerMass U x = 0) : J.edgePolynomial x = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have hcard : 0 < e.card := by rw [J.uniform e he]; exact hr
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  apply Finset.prod_eq_zero hv
  have hvU := hU e he hv
  have hle : x v ≤ innerMass U x := Finset.single_le_sum hx hvU
  exact le_antisymm (by simpa [ha] using hle) (hx v hvU)

theorem innerCoefficient_eq_zero_of_innerMass_zero
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hr : 0 < r)
    (ha : innerMass U x = 0) : innerCoefficient J U x = 0 := by
  unfold innerCoefficient
  rw [edgePolynomial_innerWeights J U hU x,
    edgePolynomial_eq_zero_of_innerMass_zero J U hU x hx hr ha, zero_div]

/-- Exact normalization, including zero inner mass, in every positive uniformity. -/
theorem edgePolynomial_eq_innerCoefficient_mul
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hr : 0 < r) :
    J.edgePolynomial x = innerCoefficient J U x * (innerMass U x) ^ r := by
  by_cases ha : innerMass U x = 0
  · rw [edgePolynomial_eq_zero_of_innerMass_zero J U hU x hx hr ha,
      innerCoefficient_eq_zero_of_innerMass_zero J U hU x hx hr ha, zero_mul]
  · exact edgePolynomial_eq_innerCoefficient_mul_of_ne_zero J U hU x ha

omit [Fintype Data] in
theorem innerCoefficient_nonneg (J : RGraph Data r) (U : Finset Data)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) : 0 ≤ innerCoefficient J U x :=
  J.edgePolynomial_nonneg (innerWeights_nonneg U x hx)

/-- The factorial in this statement is the normalization in the project's
actual finite-graph Lagrangian. -/
theorem innerCoefficient_le_lagrangian
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hr : 0 < r) :
    innerCoefficient J U x ≤ J.lagrangian / (r.factorial : ℝ) := by
  by_cases ha : innerMass U x = 0
  · rw [innerCoefficient_eq_zero_of_innerMass_zero J U hU x hx hr ha]
    exact div_nonneg J.lagrangian_nonneg (Nat.cast_nonneg _)
  · have hapos : 0 < innerMass U x := lt_of_le_of_ne (innerMass_nonneg U x hx) (Ne.symm ha)
    have h := J.normalizedPolynomial_le_lagrangian (innerWeights U x)
      (innerWeights_probability U x hx hapos)
    apply (le_div_iff₀ (show (0 : ℝ) < r.factorial by exact_mod_cast Nat.factorial_pos r)).mpr
    simpa only [innerCoefficient, mul_comm] using h

theorem normalized_edgePolynomial_le_lagrangian_mass
    (J : RGraph Data r) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hr : 0 < r) :
    (r.factorial : ℝ) * J.edgePolynomial x ≤ J.lagrangian * (innerMass U x) ^ r := by
  rw [edgePolynomial_eq_innerCoefficient_mul J U hU x hx hr]
  have hcoef := (le_div_iff₀
    (show (0 : ℝ) < r.factorial by exact_mod_cast Nat.factorial_pos r)).mp
    (innerCoefficient_le_lagrangian J U hU x hx hr)
  have h := mul_le_mul_of_nonneg_right hcoef (pow_nonneg (innerMass_nonneg U x hx) r)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem edgePolynomial_three_eq_innerCoefficient_mul
    (J : RGraph Data 3) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) :
    J.edgePolynomial x = innerCoefficient J U x * (innerMass U x) ^ 3 :=
  edgePolynomial_eq_innerCoefficient_mul J U hU x hx (by decide)

theorem innerCoefficient_three_le_lagrangian
    (J : RGraph Data 3) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) :
    innerCoefficient J U x ≤ J.lagrangian / 6 := by
  have h := innerCoefficient_le_lagrangian J U hU x hx (by decide)
  norm_num [Nat.factorial] at h
  exact h

theorem normalized_edgePolynomial_three_le_lagrangian_mass
    (J : RGraph Data 3) (U : Finset Data) (hU : ∀ e ∈ J.edges, e ⊆ U)
    (x : Data → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) :
    6 * J.edgePolynomial x ≤ J.lagrangian * (innerMass U x) ^ 3 := by
  have h := normalized_edgePolynomial_le_lagrangian_mass J U hU x hx (by decide)
  norm_num [Nat.factorial] at h
  exact h

end TuranUniversality.StructuralThree
