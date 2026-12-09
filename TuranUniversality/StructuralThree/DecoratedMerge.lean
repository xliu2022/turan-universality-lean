module

public import TuranUniversality.StructuralThree.RandomMergePolynomial
public import TuranUniversality.StructuralThree.RandomMergeArithmetic
public import TuranUniversality.StructuralThree.FiniteReductionLaw

@[expose] public section

/-! # A random merge retaining a whole inner decoration

The outer graph stays fixed. The scalar `κ` is the coefficient of one fixed
normalized inner graph, carried at the vertex `c`. A surviving active vertex
keeps that graph; if its weight becomes zero its contribution vanishes.
The resulting score is a submartingale, with an exact nonnegative gain.
-/

namespace TuranUniversality.StructuralThree.DecoratedMerge

universe u
variable {V : Type u} [DecidableEq V] {r : ℕ}

open RandomMerge RandomMergeArithmetic

def score (G : RGraph V r) (c : V) (κ : ℝ) (x : V → ℝ) : ℝ :=
  G.edgePolynomial x + κ * (x c) ^ 3

def gain (x : V → ℝ) (a b c : V) (κ : ℝ) : ℝ :=
  if c = a then κ * x a * x b * (2 * x a + x b)
  else if c = b then κ * x b * x a * (2 * x b + x a)
  else 0

theorem gain_nonneg (x : V → ℝ) (a b c : V) {κ : ℝ}
    (hx : ∀ v, 0 ≤ x v) (hκ : 0 ≤ κ) : 0 ≤ gain x a b c κ := by
  have ha := hx a
  have hb := hx b
  unfold gain
  split_ifs <;> positivity

theorem expected_inner (x : V → ℝ) (a b c : V) (κ : ℝ)
    (hab : a ≠ b) (hs : x a + x b ≠ 0) :
    x a / (x a + x b) * (κ * (weights x a b c) ^ 3) +
      (1 - x a / (x a + x b)) * (κ * (weights x b a c) ^ 3) =
        κ * (x c) ^ 3 + gain x a b c κ := by
  by_cases hca : c = a
  · subst c
    simpa [weights, gain, hab, hab.symm] using active_cubic_identity (x a) (x b) κ
  · by_cases hcb : c = b
    · subst c
      simp only [weights_self, weights_other x a b hab, zero_pow (by decide : 3 ≠ 0),
        mul_zero, zero_add]
      rw [complementary_probability hs]
      simpa [gain, hab.symm, add_comm] using active_cubic_identity (x b) (x a) κ
    · rw [weights_of_ne x a b c hca hcb, weights_of_ne x b a c hcb hca]
      simp only [gain, ite_eq_right hca, ite_eq_right hcb]
      ring

theorem expected_score (G : RGraph V r) (x : V → ℝ) (a b c : V) (κ : ℝ)
    (hab : a ≠ b) (hs : x a + x b ≠ 0) (hun : PairUncovered G a b) :
    x a / (x a + x b) * score G c κ (weights x a b) +
      (1 - x a / (x a + x b)) * score G c κ (weights x b a) =
        score G c κ x + gain x a b c κ := by
  have ho := expected_edgePolynomial G x a b hab hs hun
  have hi := expected_inner x a b c κ hab hs
  unfold score
  linarith

theorem score_le_expected_score (G : RGraph V r) (x : V → ℝ) (a b c : V) {κ : ℝ}
    (hx : ∀ v, 0 ≤ x v) (hκ : 0 ≤ κ) (hab : a ≠ b)
    (hs : x a + x b ≠ 0) (hun : PairUncovered G a b) :
    score G c κ x ≤
      x a / (x a + x b) * score G c κ (weights x a b) +
        (1 - x a / (x a + x b)) * score G c κ (weights x b a) := by
  rw [expected_score G x a b c κ hab hs hun]
  exact le_add_of_nonneg_right (gain_nonneg x a b c hx hκ)

/-- The explicit two-outcome random step. -/
noncomputable def step (x : V → ℝ) (a b : V) (ha : 0 < x a) (hb : 0 < x b) :
    FiniteLaw (V → ℝ) :=
  .mix (x a / (x a + x b)) (probability_nonneg ha.le hb.le)
    (probability_le_one hb.le (add_pos ha hb))
    (.pure (weights x a b)) (.pure (weights x b a))

theorem step_expect_coordinate (x : V → ℝ) (a b : V) (ha : 0 < x a)
    (hb : 0 < x b) (hab : a ≠ b) (v : V) :
    (step x a b ha hb).expect (fun y => y v) = x v :=
  expected_coordinate x a b hab (ne_of_gt (add_pos ha hb)) v

theorem step_expect_outer (G : RGraph V r) (x : V → ℝ) (a b : V)
    (ha : 0 < x a) (hb : 0 < x b) (hab : a ≠ b) (hun : PairUncovered G a b) :
    (step x a b ha hb).expect G.edgePolynomial = G.edgePolynomial x :=
  expected_edgePolynomial G x a b hab (ne_of_gt (add_pos ha hb)) hun

theorem step_expect_score (G : RGraph V r) (x : V → ℝ) (a b c : V) (κ : ℝ)
    (ha : 0 < x a) (hb : 0 < x b) (hab : a ≠ b) (hun : PairUncovered G a b) :
    (step x a b ha hb).expect (score G c κ) = score G c κ x + gain x a b c κ :=
  expected_score G x a b c κ hab (ne_of_gt (add_pos ha hb)) hun

end TuranUniversality.StructuralThree.DecoratedMerge
