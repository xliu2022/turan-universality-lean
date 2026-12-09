module

public import TuranUniversality.StructuralThree.MacroPolynomial

@[expose] public section

/-! # Explicit error bounds for finite rational polynomial data

Each occurrence of a variable contributes to the error bound, including
repeated variables in a monomial. The resulting rational constant is
computed directly from the actual finite coefficient and variable data.
-/

namespace TuranUniversality.StructuralThree.RationalPolynomialData

universe u

variable {V : Type u}

/-- An executable rational Lipschitz bound on the unit cube. -/
def lipschitzConstant (T : RationalPolynomialData V) : ℚ :=
  (T.map fun t => |t.1| * (t.2.card : ℚ)).sum

theorem lipschitzConstant_nonneg (T : RationalPolynomialData V) :
    0 ≤ T.lipschitzConstant := by
  induction T using Multiset.induction_on with
  | empty => simp [lipschitzConstant]
  | cons t T ih =>
    simp only [lipschitzConstant, Multiset.map_cons, Multiset.sum_cons]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ih

/-- A product of factors of absolute value at most one has the same bound. -/
theorem abs_prod_le_one (s : Multiset V) (p : V → ℝ)
    (hp : ∀ i, |p i| ≤ 1) : |(s.map p).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    simpa only [one_mul] using mul_le_mul (hp i) ih (abs_nonneg _) zero_le_one

/-- The product error counts every occurrence in the multiset of variables. -/
theorem abs_prod_sub_prod_le (s : Multiset V) (p q : V → ℝ) (δ : ℝ)
    (hp : ∀ i, |p i| ≤ 1) (hq : ∀ i, |q i| ≤ 1)
    (hδ : 0 ≤ δ) (hpq : ∀ i, |p i - q i| ≤ δ) :
    |(s.map p).prod - (s.map q).prod| ≤ (s.card : ℝ) * δ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one]
    calc
      |p i * (s.map p).prod - q i * (s.map q).prod| =
          |p i * ((s.map p).prod - (s.map q).prod) +
            (p i - q i) * (s.map q).prod| := by congr 1; ring
      _ ≤ |p i * ((s.map p).prod - (s.map q).prod)| +
          |(p i - q i) * (s.map q).prod| := abs_add_le _ _
      _ = |p i| * |(s.map p).prod - (s.map q).prod| +
          |p i - q i| * |(s.map q).prod| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((s.card : ℝ) * δ) + δ * 1 :=
        add_le_add
          (mul_le_mul (hp i) ih (abs_nonneg _) zero_le_one)
          (mul_le_mul (hpq i) (abs_prod_le_one s q hq) (abs_nonneg _) hδ)
      _ = ((s.card : ℝ) + 1) * δ := by ring

/-- The real interpretation of the executable rational coefficient bound. -/
theorem lipschitzConstant_cast (T : RationalPolynomialData V) :
    (T.lipschitzConstant : ℝ) =
      (T.map fun t => |(t.1 : ℝ)| * (t.2.card : ℝ)).sum := by
  simp [lipschitzConstant, Rat.cast_multiset_sum, Multiset.map_map]

/-- An explicit uniform error estimate on the unit cube. No bound on the
number of variables or on the degrees of the monomials is required. -/
theorem eval_sub_eval_abs_le (T : RationalPolynomialData V) (p q : V → ℝ) (δ : ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hδ : 0 ≤ δ) (hpq : ∀ i, |p i - q i| ≤ δ) :
    |T.eval p - T.eval q| ≤ (T.lipschitzConstant : ℝ) * δ := by
  have hp' (i : V) : |p i| ≤ 1 := by rw [abs_of_nonneg (hp i).1]; exact (hp i).2
  have hq' (i : V) : |q i| ≤ 1 := by rw [abs_of_nonneg (hq i).1]; exact (hq i).2
  rw [lipschitzConstant_cast]
  induction T using Multiset.induction_on with
  | empty => simp [eval]
  | cons t T ih =>
    simp only [eval, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    calc
      |((algebraMap ℚ ℝ) t.1 * (t.2.map p).prod +
          (T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map p).prod).sum) -
          ((algebraMap ℚ ℝ) t.1 * (t.2.map q).prod +
          (T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map q).prod).sum)| =
          |(t.1 : ℝ) * ((t.2.map p).prod - (t.2.map q).prod) +
          ((T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map p).prod).sum -
          (T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map q).prod).sum)| := by
            congr 1
            rw [show (algebraMap ℚ ℝ) t.1 = (t.1 : ℝ) by simp]
            ring
      _ ≤ |(t.1 : ℝ) * ((t.2.map p).prod - (t.2.map q).prod)| +
          |(T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map p).prod).sum -
            (T.map fun t => (algebraMap ℚ ℝ) t.1 * (t.2.map q).prod).sum| := abs_add_le _ _
      _ ≤ |(t.1 : ℝ)| * ((t.2.card : ℝ) * δ) +
          (T.map fun t => |(t.1 : ℝ)| * (t.2.card : ℝ)).sum * δ := by
            rw [abs_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left
                (abs_prod_sub_prod_le t.2 p q δ hp' hq' hδ hpq) (abs_nonneg _)) ih
      _ = (|(t.1 : ℝ)| * (t.2.card : ℝ) +
          (T.map fun t => |(t.1 : ℝ)| * (t.2.card : ℝ)).sum) * δ := by ring

/-- Exact rational evaluation agrees with evaluation after casting the inputs. -/
theorem evalRat_cast (T : RationalPolynomialData V) (p : V → ℚ) :
    (T.evalRat p : ℝ) = T.eval (fun i => (p i : ℝ)) := by
  simp [evalRat, eval, Rat.cast_multiset_sum, Rat.cast_multiset_prod, Multiset.map_map]

end TuranUniversality.StructuralThree.RationalPolynomialData
