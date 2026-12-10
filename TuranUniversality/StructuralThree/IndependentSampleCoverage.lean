module

public import TuranUniversality.StructuralThree.IndependentVectorSampling
public import TuranUniversality.StructuralThree.FiniteLawTransfer

@[expose] public section

/-! # Coverage failure under genuine independent representative sampling

The probability of an uncovered sampled support is bounded by the explicit
pair-marginal sum. Zero-mass slots do not count as vertices of that support.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.IndependentSampleCoverage

open scoped BigOperators Classical
open FiniteIndependentSamples

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def Covered (A : V → V → Prop) (m : I → ℝ) (ω : I → V) : Prop :=
  ∀ i j, 0 < m i → 0 < m j → i ≠ j → A (ω i) (ω j)

def pairBudget (A : V → V → Prop) (μ : I → V → ℝ) (m : I → ℝ) : ℝ :=
  ∑ i, ∑ j, if 0 < m i ∧ 0 < m j ∧ i ≠ j then
    ∑ a, ∑ b, μ i a * μ j b * if A a b then 0 else 1 else 0

def failure (A : V → V → Prop) (m : I → ℝ) (ω : I → V) : ℝ :=
  if Covered A m ω then 0 else 1

omit [DecidableEq I] [Fintype V] in
theorem sampled_positive_iff (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (ω : I → V) (v : V) :
    0 < sampledWeights m ω v ↔ ∃ i, 0 < m i ∧ ω i = v := by
  unfold sampledWeights
  rw [Finset.sum_pos_iff_of_nonneg]
  · constructor
    · rintro ⟨i, _, hi⟩
      by_cases hv : ω i = v
      · exact ⟨i, by simpa only [ite_eq_left hv] using hi, hv⟩
      · simp only [ite_eq_right hv] at hi
        exact (lt_irrefl 0 hi).elim
    · rintro ⟨i, hi, hv⟩
      exact ⟨i, Finset.mem_univ i, by simpa only [ite_eq_left hv] using hi⟩
  · intro i _
    split_ifs
    · exact hm i
    · exact le_rfl

omit [DecidableEq I] [Fintype V] in
theorem original_support_covered (A : V → V → Prop) (m : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (ω : I → V) (hω : Covered A m ω) (a b : V)
    (ha : 0 < sampledWeights m ω a) (hb : 0 < sampledWeights m ω b) (hab : a ≠ b) : A a b := by
  obtain ⟨i, hi, hia⟩ := (sampled_positive_iff m hm ω a).mp ha
  obtain ⟨j, hj, hjb⟩ := (sampled_positive_iff m hm ω b).mp hb
  have hij : i ≠ j := fun hij => hab (hia.symm.trans (hij ▸ hjb))
  simpa only [hia, hjb] using hω i j hi hj hij

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem injective_positive (A : V → V → Prop) (hirr : ∀ v, ¬ A v v)
    (m : I → ℝ) (ω : I → V) (hω : Covered A m ω)
    (i j : I) (hi : 0 < m i) (hj : 0 < m j) (he : ω i = ω j) : i = j := by
  by_contra hij
  have ha := hω i j hi hj hij
  rw [he] at ha
  exact hirr _ ha

omit [DecidableEq I] [Fintype V] in
theorem sampled_at_slot (A : V → V → Prop) (hirr : ∀ v, ¬ A v v)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (ω : I → V) (hω : Covered A m ω)
    (i : I) (hi : 0 < m i) : sampledWeights m ω (ω i) = m i := by
  unfold sampledWeights
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left rfl
  · intro j _ hji
    by_cases hj : 0 < m j
    · exact ite_eq_right (fun he => hji (injective_positive A hirr m ω hω j i hj hi he))
    · have hz : m j = 0 := le_antisymm (le_of_not_gt hj) (hm j)
      simp only [hz, ite_self]
  · simp

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem failure_nonneg (A : V → V → Prop) (m : I → ℝ) (ω : I → V) :
    0 ≤ failure A m ω := by unfold failure; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
theorem failure_le_pair_count (A : V → V → Prop) (m : I → ℝ) (ω : I → V) :
    failure A m ω ≤ ∑ i, ∑ j,
      if 0 < m i ∧ 0 < m j ∧ i ≠ j ∧ ¬ A (ω i) (ω j) then (1 : ℝ) else 0 := by
  let f (i j : I) : ℝ :=
    if 0 < m i ∧ 0 < m j ∧ i ≠ j ∧ ¬ A (ω i) (ω j) then 1 else 0
  have hf (i j : I) : 0 ≤ f i j := by unfold f; split_ifs <;> norm_num
  by_cases hω : Covered A m ω
  · rw [failure, ite_eq_left hω]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hf i j))
  · have hbad := hω
    simp only [Covered, not_forall, ne_eq] at hbad
    obtain ⟨i, j, hi, hj, hij, hA⟩ := hbad
    have hjle := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hf i j) (Finset.mem_univ j)
    have hile := Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun j _ => hf i j)) (Finset.mem_univ i)
    have hterm : f i j = 1 := ite_eq_left ⟨hi, hj, hij, hA⟩
    rw [hterm] at hjle
    rw [failure, ite_eq_right hω]
    exact hjle.trans hile

theorem expected_failure_le (A : V → V → Prop) (μ : I → V → ℝ)
    (hμ : ∀ i, ProbabilityWeights (μ i)) (m : I → ℝ) :
    (law μ hμ).expect (failure A m) ≤ pairBudget A μ m := by
  have hb := FiniteLaw.expect_mono ((law μ hμ).all_of_forall (failure_le_pair_count A m))
  apply hb.trans
  simp only [pairBudget, FiniteLaw.expect_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : 0 < m i ∧ 0 < m j ∧ i ≠ j
  · have he (ω : I → V) :
        (if 0 < m i ∧ 0 < m j ∧ i ≠ j ∧ ¬ A (ω i) (ω j) then (1 : ℝ) else 0) =
          if A (ω i) (ω j) then 0 else 1 := by
      by_cases ha : A (ω i) (ω j) <;> simp [h.1, h.2.1, h.2.2, ha]
    simp_rw [he]
    rw [expect_pair μ hμ i j h.2.2 (fun a b => if A a b then (0 : ℝ) else 1), ite_eq_left h]
  · have he (ω : I → V) :
        (if 0 < m i ∧ 0 < m j ∧ i ≠ j ∧ ¬ A (ω i) (ω j) then (1 : ℝ) else 0) = 0 := by
      apply ite_eq_right
      intro h'
      exact h ⟨h'.1, h'.2.1, h'.2.2.1⟩
    simp only [he, FiniteLaw.expect_const, ite_eq_right h, le_refl]

end TuranUniversality.StructuralThree.IndependentSampleCoverage
