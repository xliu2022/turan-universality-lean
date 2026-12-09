module

public import TuranUniversality.StructuralThree.RandomMergePolynomial

@[expose] public section

/-! # Averaging the actual outer polynomial over one retained endpoint

If every outer edge meets an endpoint set in at most one vertex, transfer the
whole endpoint mass to one chosen endpoint. Sampling that endpoint proportionally
to its original weight preserves every coordinate and the actual outer polynomial
in expectation. The total endpoint mass is fixed in every outcome, so a separately
retained normalized inner decoration has exactly the same contribution.

This is the polynomial part of protected cloning. It does not assert that a
particular forbidden-pattern grammar is closed under copying an outer row.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.RandomClone

universe u
variable {V : Type u} [DecidableEq V]

/-- The original mass on the endpoint set. -/
def mass (x : V → ℝ) (U : Finset V) : ℝ := ∑ v ∈ U, x v

/-- Coarse weights after retaining the outer row indexed by `u`. -/
def weights (x : V → ℝ) (U : Finset V) (u v : V) : ℝ :=
  if v ∈ U then if v = u then mass x U else 0 else x v

omit [DecidableEq V] in
theorem mass_nonneg (x : V → ℝ) (U : Finset V) (hx : ∀ v ∈ U, 0 ≤ x v) :
    0 ≤ mass x U := Finset.sum_nonneg hx

theorem weights_self (x : V → ℝ) (U : Finset V) (u : V) (hu : u ∈ U) :
    weights x U u u = mass x U := by simp [weights, hu]

theorem weights_other (x : V → ℝ) (U : Finset V) (u v : V)
    (hv : v ∈ U) (hvu : v ≠ u) : weights x U u v = 0 := by
  simp [weights, hv, hvu]

theorem weights_outside (x : V → ℝ) (U : Finset V) (u v : V) (hv : v ∉ U) :
    weights x U u v = x v := by simp [weights, hv]

theorem weights_nonneg (x : V → ℝ) (U : Finset V) (u : V)
    (hx : ∀ v, 0 ≤ x v) : ∀ v, 0 ≤ weights x U u v := by
  intro v
  unfold weights
  split_ifs
  · exact mass_nonneg x U (fun v _ => hx v)
  · exact le_refl 0
  · exact hx v

/-- The mass of the whole endpoint set is fixed, outcome by outcome. -/
theorem mass_weights (x : V → ℝ) (U : Finset V) (u : V) (hu : u ∈ U) :
    mass (weights x U u) U = mass x U := by
  change (∑ v ∈ U, weights x U u v) = mass x U
  calc
    _ = ∑ v ∈ U, if v = u then mass x U else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [weights, hv]
    _ = _ := by simp [hu]

theorem support_inside_singleton (x : V → ℝ) (U : Finset V) (u v : V)
    (hv : v ∈ U) (hpos : 0 < weights x U u v) : v = u := by
  by_contra hne
  rw [weights_other x U u v hv hne] at hpos
  exact (lt_irrefl 0) hpos

/-- Multiplying by the mass removes every division from coordinate averaging. -/
theorem weighted_coordinate (x : V → ℝ) (U : Finset V) (v : V) :
    (∑ u ∈ U, x u * weights x U u v) = mass x U * x v := by
  by_cases hv : v ∈ U
  · simp only [weights, ite_eq_left hv]
    rw [Finset.sum_eq_single_of_mem v hv]
    · simp
      ring
    · intro u _ huv
      simp [Ne.symm huv]
  · simp only [weights, ite_eq_right hv]
    exact (Finset.sum_mul U x (x v)).symm

theorem expected_coordinate (x : V → ℝ) (U : Finset V)
    (hmass : mass x U ≠ 0) (v : V) :
    (∑ u ∈ U, x u / mass x U * weights x U u v) = x v := by
  calc
    _ = (∑ u ∈ U, x u * weights x U u v) / mass x U := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = x v := by rw [weighted_coordinate]; field_simp

omit [DecidableEq V] in
theorem choice_weights_sum (x : V → ℝ) (U : Finset V) (hmass : mass x U ≠ 0) :
    ∑ u ∈ U, x u / mass x U = 1 := by
  rw [← Finset.sum_div]
  exact div_self hmass

omit [DecidableEq V] in
theorem choice_weights_nonneg (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) : ∀ u ∈ U, 0 ≤ x u / mass x U := by
  intro u hu
  exact div_nonneg (hx u hu) (mass_nonneg x U hx)

/-- Any original category has the same expected coarse mass. -/
theorem expected_category_mass (x : V → ℝ) (U C : Finset V)
    (hmass : mass x U ≠ 0) :
    (∑ u ∈ U, x u / mass x U * ∑ v ∈ C, weights x U u v) = ∑ v ∈ C, x v := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => expected_coordinate x U hmass v)

section FiniteWeights

variable [Fintype V]

theorem sum_weights (x : V → ℝ) (U : Finset V) (u : V) (hu : u ∈ U) :
    ∑ v, weights x U u v = ∑ v, x v := by
  have hsplit (f : V → ℝ) : (∑ v, f v) = (∑ v ∈ U, f v) + ∑ v ∈ Finset.univ \ U, f v := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U)]
  rw [hsplit (weights x U u), hsplit x]
  have hinner := mass_weights x U u hu
  change (∑ v ∈ U, weights x U u v) = ∑ v ∈ U, x v at hinner
  rw [hinner]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  exact weights_outside x U u v (Finset.mem_sdiff.mp hv).2

theorem probabilityWeights (x : V → ℝ) (U : Finset V) (u : V) (hu : u ∈ U)
    (hx : ProbabilityWeights x) : ProbabilityWeights (weights x U u) := by
  exact ⟨weights_nonneg x U u hx.1, (sum_weights x U u hu).trans hx.2⟩

end FiniteWeights

variable {r : ℕ}

/-- Every actual outer edge meets the endpoint set at most once. -/
def AtMostOne (G : RGraph V r) (U : Finset V) : Prop :=
  ∀ e ∈ G.edges, ∀ a ∈ e, a ∈ U → ∀ b ∈ e, b ∈ U → a = b

theorem atMostOne_of_pairUncovered (G : RGraph V r) (U : Finset V)
    (h : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → RandomMerge.PairUncovered G a b) :
    AtMostOne G U := by
  intro e he a ha hau b hb hbu
  by_contra hab
  exact h a hau b hbu hab e he ⟨ha, hb⟩

theorem product_weights_no_endpoint (x : V → ℝ) (U : Finset V) (u : V)
    (e : Finset V) (he : ∀ v ∈ e, v ∉ U) :
    (∏ v ∈ e, weights x U u v) = ∏ v ∈ e, x v := by
  exact Finset.prod_congr rfl (fun v hv => weights_outside x U u v (he v hv))

theorem product_weights_one_endpoint (x : V → ℝ) (U : Finset V) (u a : V)
    (e : Finset V) (ha : a ∈ e)
    (he : ∀ v ∈ e, v ∈ U → v = a) :
    (∏ v ∈ e, weights x U u v) = weights x U u a * ∏ v ∈ e.erase a, x v := by
  rw [← Finset.mul_prod_erase e (weights x U u) ha]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact weights_outside x U u v (fun hvu =>
    (Finset.mem_erase.mp hv).1 (he v (Finset.mem_erase.mp hv).2 hvu))

/-- Averaging an actual squarefree edge monomial. -/
theorem weighted_product (x : V → ℝ) (U : Finset V) (e : Finset V)
    (he : ∀ a ∈ e, a ∈ U → ∀ b ∈ e, b ∈ U → a = b) :
    (∑ u ∈ U, x u * ∏ v ∈ e, weights x U u v) =
      mass x U * ∏ v ∈ e, x v := by
  by_cases hex : ∃ a ∈ e, a ∈ U
  · obtain ⟨a, ha, hau⟩ := hex
    have hsingle : ∀ v ∈ e, v ∈ U → v = a := fun v hv hvu => he v hv hvu a ha hau
    simp_rw [product_weights_one_endpoint x U _ a e ha hsingle]
    calc
      _ = (∑ u ∈ U, x u * weights x U u a) * ∏ v ∈ e.erase a, x v := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = mass x U * (x a * ∏ v ∈ e.erase a, x v) := by rw [weighted_coordinate]; ring
      _ = _ := by rw [Finset.mul_prod_erase e x ha]
  · have hnone : ∀ v ∈ e, v ∉ U := by
      intro v hv hvu
      exact hex ⟨v, hv, hvu⟩
    simp_rw [product_weights_no_endpoint x U _ e hnone]
    exact (Finset.sum_mul U x (∏ v ∈ e, x v)).symm

/-- The averaging identity for the actual outer edge set, with no denominators. -/
theorem weighted_edgePolynomial (G : RGraph V r) (x : V → ℝ) (U : Finset V)
    (hG : AtMostOne G U) :
    (∑ u ∈ U, x u * G.edgePolynomial (weights x U u)) =
      mass x U * G.edgePolynomial x := by
  unfold RGraph.edgePolynomial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e he => weighted_product x U e (hG e he))

/-- The first protected-cloning random choice conserves the actual outer score. -/
theorem expected_edgePolynomial (G : RGraph V r) (x : V → ℝ) (U : Finset V)
    (hG : AtMostOne G U) (hmass : mass x U ≠ 0) :
    (∑ u ∈ U, x u / mass x U * G.edgePolynomial (weights x U u)) =
      G.edgePolynomial x := by
  calc
    _ = (∑ u ∈ U, x u * G.edgePolynomial (weights x U u)) / mass x U := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = G.edgePolynomial x := by rw [weighted_edgePolynomial G x U hG]; field_simp

/-- A separately retained normalized inner graph contributes the same amount in
every cloning outcome. The coefficient is arbitrary and need not be its Lagrangian. -/
theorem inner_contribution_preserved (x : V → ℝ) (U : Finset V) (u : V)
    (hu : u ∈ U) (κ : ℝ) :
    κ * (mass (weights x U u) U) ^ 3 = κ * (mass x U) ^ 3 := by
  rw [mass_weights x U u hu]

theorem expected_total_score (G : RGraph V r) (x : V → ℝ) (U : Finset V)
    (hG : AtMostOne G U) (hmass : mass x U ≠ 0) (κ : ℝ) :
    (∑ u ∈ U, x u / mass x U *
      (G.edgePolynomial (weights x U u) + κ * (mass (weights x U u) U) ^ 3)) =
        G.edgePolynomial x + κ * (mass x U) ^ 3 := by
  have hinner : ∀ u ∈ U, κ * (mass (weights x U u) U) ^ 3 = κ * (mass x U) ^ 3 :=
    fun u hu => inner_contribution_preserved x U u hu κ
  calc
    _ = (∑ u ∈ U, x u / mass x U * G.edgePolynomial (weights x U u)) +
        (∑ u ∈ U, x u / mass x U) * (κ * (mass x U) ^ 3) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [hinner u hu]
      ring
    _ = _ := by rw [expected_edgePolynomial G x U hG hmass, choice_weights_sum x U hmass, one_mul]

end TuranUniversality.StructuralThree.RandomClone
