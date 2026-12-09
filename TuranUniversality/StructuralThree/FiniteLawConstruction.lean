module

public import TuranUniversality.StructuralThree.FiniteReductionLaw

@[expose] public section

/-! # Finite probability vectors as binary probability trees

This construction realizes an arbitrary finite probability vector exactly.
Every leaf has strictly positive original probability, so a zero-mass point
does not need a certificate when this law selects an inner endpoint.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.FiniteLaw

universe u
variable {ι : Type u}

/-- Every finite probability vector is represented by a finite binary law,
with no zero-weight points among its leaves. -/
theorem exists_of_finset (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1) :
    ∃ μ : FiniteLaw ι,
      μ.All (fun i => i ∈ s ∧ 0 < p i) ∧
      ∀ f : ι → ℝ, μ.expect f = ∑ i ∈ s, p i * f i := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp at hs
  | @insert a s ha ih =>
      have hpa : 0 ≤ p a := hp a (Finset.mem_insert_self a s)
      have hps : ∀ i ∈ s, 0 ≤ p i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
      have hsum : p a + ∑ i ∈ s, p i = 1 := by simpa only [Finset.sum_insert ha] using hs
      have hrest : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg hps
      have hpa1 : p a ≤ 1 := by linarith
      by_cases hzero : p a = 0
      · have hs' : ∑ i ∈ s, p i = 1 := by linarith
        obtain ⟨μ, hμ, he⟩ := ih p hps hs'
        refine ⟨μ, hμ.imp (fun i hi => ⟨Finset.mem_insert_of_mem hi.1, hi.2⟩), ?_⟩
        intro f
        simpa [Finset.sum_insert ha, hzero] using he f
      · have hpa0 : 0 < p a := lt_of_le_of_ne hpa (Ne.symm hzero)
        by_cases hone : p a = 1
        · have hs0 : ∑ i ∈ s, p i = 0 := by linarith
          have hpi0 : ∀ i ∈ s, p i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg hps).mp hs0
          refine ⟨.pure a, ⟨Finset.mem_insert_self a s, hpa0⟩, ?_⟩
          intro f
          simp only [expect_pure, Finset.sum_insert ha, hone, one_mul]
          have hterm : ∑ i ∈ s, p i * f i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hpi0 i hi, zero_mul]
          simp [hterm]
        · have hpa_lt : p a < 1 := lt_of_le_of_ne hpa1 hone
          have hden : 0 < 1 - p a := sub_pos.mpr hpa_lt
          have hden0 : 1 - p a ≠ 0 := ne_of_gt hden
          have hnormalized : ∑ i ∈ s, p i / (1 - p a) = 1 := by
            rw [← Finset.sum_div]
            apply (div_eq_one_iff_eq hden0).mpr
            linarith
          obtain ⟨ν, hν, heν⟩ := ih (fun i => p i / (1 - p a))
            (fun i hi => div_nonneg (hps i hi) hden.le) hnormalized
          refine ⟨.mix (p a) hpa hpa1 (.pure a) ν, ?_, ?_⟩
          · refine ⟨⟨Finset.mem_insert_self a s, hpa0⟩, hν.imp (fun i hi => ?_)⟩
            exact ⟨Finset.mem_insert_of_mem hi.1,
              (div_pos_iff_of_pos_right hden).mp hi.2⟩
          · intro f
            rw [expect_mix, expect_pure, heν, Finset.sum_insert ha, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            field_simp

/-- Finite probability vectors on the whole index type admit an exact law. -/
theorem exists_of_weights [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ μ : FiniteLaw ι,
      μ.All (fun i => 0 < p i) ∧
      ∀ f : ι → ℝ, μ.expect f = ∑ i, p i * f i := by
  obtain ⟨μ, hμ, he⟩ := exists_of_finset Finset.univ p (fun i _ => hp i) hs
  exact ⟨μ, hμ.imp (fun _ hi => hi.2), he⟩

/-- A chosen binary realization of a finite probability vector. -/
noncomputable def ofWeights [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : FiniteLaw ι :=
  Classical.choose (exists_of_weights p hp hs)

theorem ofWeights_all_pos [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (ofWeights p hp hs).All (fun i => 0 < p i) :=
  (Classical.choose_spec (exists_of_weights p hp hs)).1

theorem ofWeights_expect [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (f : ι → ℝ) :
    (ofWeights p hp hs).expect f = ∑ i, p i * f i :=
  (Classical.choose_spec (exists_of_weights p hp hs)).2 f

end TuranUniversality.StructuralThree.FiniteLaw
