module

public import TuranUniversality.Hypergraph.Polynomial
public import Mathlib.Tactic

@[expose] public section

/-! # Actual polynomial identities for an uncovered random merge

Two vertices that occur in no common edge can be merged in either direction.
Choosing the surviving vertex proportionally to its current mass preserves
every coordinate in expectation and preserves the actual edge polynomial.
Each outcome removes one positive coordinate, giving a finite termination
measure independently of any legality condition on a presentation.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.RandomMerge

universe u

variable {V : Type u} [DecidableEq V]

/-- Transfer the mass of `b` to `a`, retaining every other coordinate. -/
def weights (x : V → ℝ) (a b : V) (v : V) : ℝ :=
  if v = a then x a + x b else if v = b then 0 else x v

@[simp] theorem weights_self (x : V → ℝ) (a b : V) :
    weights x a b a = x a + x b := by simp [weights]

@[simp] theorem weights_other (x : V → ℝ) (a b : V) (hab : a ≠ b) :
    weights x a b b = 0 := by simp [weights, hab.symm]

theorem weights_of_ne (x : V → ℝ) (a b v : V) (hva : v ≠ a) (hvb : v ≠ b) :
    weights x a b v = x v := by simp [weights, hva, hvb]

theorem weights_nonneg (x : V → ℝ) (a b : V) (hx : ∀ v, 0 ≤ x v) :
    ∀ v, 0 ≤ weights x a b v := by
  intro v
  unfold weights
  split_ifs
  · exact add_nonneg (hx a) (hx b)
  · exact le_refl 0
  · exact hx v

theorem weights_eq_add_sub (x : V → ℝ) (a b : V) (hab : a ≠ b) (v : V) :
    weights x a b v = x v + (if v = a then x b else 0) -
      (if v = b then x b else 0) := by
  by_cases hva : v = a
  · subst v
    simp [weights, hab]
  · by_cases hvb : v = b
    · subst v
      simp [weights, hab.symm]
    · simp [weights, hva, hvb]

/-- The division-free barycentric identity at each individual coordinate. -/
theorem weighted_coordinate (x : V → ℝ) (a b : V) (hab : a ≠ b) (v : V) :
    x a * weights x a b v + x b * weights x b a v = (x a + x b) * x v := by
  by_cases hva : v = a
  · subst v
    simp [weights, hab]
    ring
  · by_cases hvb : v = b
    · subst v
      simp [weights, hab.symm]
      ring
    · simp [weights, hva, hvb]
      ring

/-- Every fixed coordinate is a martingale under mass-proportional merging. -/
theorem expected_coordinate (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (hsum : x a + x b ≠ 0) (v : V) :
    x a / (x a + x b) * weights x a b v +
      (1 - x a / (x a + x b)) * weights x b a v = x v := by
  apply (mul_left_cancel₀ hsum)
  field_simp
  nlinarith [weighted_coordinate x a b hab v]

section FiniteWeights

variable [Fintype V]

theorem sum_weights (x : V → ℝ) (a b : V) (hab : a ≠ b) :
    ∑ v, weights x a b v = ∑ v, x v := by
  simp_rw [weights_eq_add_sub x a b hab]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem probabilityWeights (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (hx : ProbabilityWeights x) : ProbabilityWeights (weights x a b) := by
  exact ⟨weights_nonneg x a b hx.1, (sum_weights x a b hab).trans hx.2⟩

/-- All positive coordinates, including the coordinates outside the data set. -/
noncomputable def positiveSupport (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => 0 < x v)

omit [DecidableEq V] in
@[simp] theorem mem_positiveSupport (x : V → ℝ) (v : V) :
    v ∈ positiveSupport x ↔ 0 < x v := by
  classical
  simp [positiveSupport]

theorem positiveSupport_weights (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (ha : 0 < x a) (hb : 0 ≤ x b) :
    positiveSupport (weights x a b) = (positiveSupport x).erase b := by
  classical
  ext v
  by_cases hva : v = a
  · subst v
    simp [weights, hab, ha, add_pos_of_pos_of_nonneg ha hb]
  · by_cases hvb : v = b
    · subst v
      simp [weights, hab.symm]
    · simp [weights, hva, hvb]

theorem positiveSupport_card_lt (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (ha : 0 < x a) (hb : 0 < x b) :
    (positiveSupport (weights x a b)).card < (positiveSupport x).card := by
  rw [positiveSupport_weights x a b hab ha hb.le]
  exact Finset.card_erase_lt_of_mem ((mem_positiveSupport x b).mpr hb)

/-- A fixed weighted category, not necessarily a whole type, has unchanged
expected mass. The test function may have arbitrary real coefficients. -/
theorem expected_linear_statistic (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (hsum : x a + x b ≠ 0) (f : V → ℝ) :
    x a / (x a + x b) * (∑ v, f v * weights x a b v) +
      (1 - x a / (x a + x b)) * (∑ v, f v * weights x b a v) =
        ∑ v, f v * x v := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hv := expected_coordinate x a b hab hsum v
  calc
    _ = f v * (x a / (x a + x b) * weights x a b v +
        (1 - x a / (x a + x b)) * weights x b a v) := by ring
    _ = _ := by rw [hv]

end FiniteWeights

theorem expected_category_mass (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (hsum : x a + x b ≠ 0) (U : Finset V) :
    x a / (x a + x b) * (∑ v ∈ U, weights x a b v) +
      (1 - x a / (x a + x b)) * (∑ v ∈ U, weights x b a v) =
        ∑ v ∈ U, x v := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => expected_coordinate x a b hab hsum v)

variable {r : ℕ}

/-- The pair is uncovered in the actual edge set. -/
def PairUncovered (G : RGraph V r) (a b : V) : Prop :=
  ∀ e ∈ G.edges, ¬ (a ∈ e ∧ b ∈ e)

theorem pairUncovered_symm (G : RGraph V r) (a b : V)
    (h : PairUncovered G a b) : PairUncovered G b a := by
  intro e he hba
  exact h e he ⟨hba.2, hba.1⟩

theorem product_weights_keep (x : V → ℝ) (a b : V) (e : Finset V)
    (ha : a ∈ e) (hb : b ∉ e) :
    (∏ v ∈ e, weights x a b v) = (x a + x b) * ∏ v ∈ e.erase a, x v := by
  rw [← Finset.mul_prod_erase e (weights x a b) ha, weights_self]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact weights_of_ne x a b v (Finset.mem_erase.mp hv).1
    (fun hvb => hb (hvb ▸ (Finset.mem_erase.mp hv).2))

theorem product_weights_kill (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (e : Finset V) (hb : b ∈ e) :
    (∏ v ∈ e, weights x a b v) = 0 := by
  exact Finset.prod_eq_zero hb (weights_other x a b hab)

theorem product_weights_unchanged (x : V → ℝ) (a b : V) (e : Finset V)
    (ha : a ∉ e) (hb : b ∉ e) :
    (∏ v ∈ e, weights x a b v) = ∏ v ∈ e, x v := by
  apply Finset.prod_congr rfl
  intro v hv
  exact weights_of_ne x a b v (fun hva => ha (hva ▸ hv)) (fun hvb => hb (hvb ▸ hv))

/-- The actual monomial identity uses only the absence of the pair in this edge. -/
theorem weighted_product (x : V → ℝ) (a b : V) (hab : a ≠ b)
    (e : Finset V) (hun : ¬ (a ∈ e ∧ b ∈ e)) :
    x a * (∏ v ∈ e, weights x a b v) +
      x b * (∏ v ∈ e, weights x b a v) =
        (x a + x b) * ∏ v ∈ e, x v := by
  by_cases ha : a ∈ e
  · have hb : b ∉ e := fun hb => hun ⟨ha, hb⟩
    rw [product_weights_keep x a b e ha hb,
      product_weights_kill x b a hab.symm e ha,
      ← Finset.mul_prod_erase e x ha]
    ring
  · by_cases hb : b ∈ e
    · rw [product_weights_kill x a b hab e hb,
        product_weights_keep x b a e hb ha,
        ← Finset.mul_prod_erase e x hb]
      ring
    · rw [product_weights_unchanged x a b e ha hb,
        product_weights_unchanged x b a e hb ha]
      ring

/-- Division-free conservation of the actual edge polynomial. -/
theorem weighted_edgePolynomial (G : RGraph V r) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (hun : PairUncovered G a b) :
    x a * G.edgePolynomial (weights x a b) +
      x b * G.edgePolynomial (weights x b a) =
        (x a + x b) * G.edgePolynomial x := by
  unfold RGraph.edgePolynomial
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e he => weighted_product x a b hab e (hun e he))

/-- Mass-proportional merging preserves the outer polynomial exactly in expectation. -/
theorem expected_edgePolynomial (G : RGraph V r) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (hsum : x a + x b ≠ 0) (hun : PairUncovered G a b) :
    x a / (x a + x b) * G.edgePolynomial (weights x a b) +
      (1 - x a / (x a + x b)) * G.edgePolynomial (weights x b a) =
        G.edgePolynomial x := by
  apply (mul_left_cancel₀ hsum)
  field_simp
  nlinarith [weighted_edgePolynomial G x a b hab hun]

end TuranUniversality.StructuralThree.RandomMerge
