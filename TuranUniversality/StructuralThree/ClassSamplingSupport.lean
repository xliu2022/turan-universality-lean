module

public import TuranUniversality.StructuralThree.ClassRepresentativeSampling

@[expose] public section

/-! # Literal support and single-cell preservation for independent samples -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingSupport

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false

variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]

abbrev Supported (c : V → J) (x : V → ℝ) (S : Finset J) (N : ℕ) (a₀ : V)
    (ω : Slot S N → V) : Prop := ∀ i, 0 < slotProbability (vector c x S N) a₀ i (ω i)

theorem all_supported (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (a₀ : V) :
    (law (slotProbability (vector c x S N) a₀)
      (slotProbability_probability (vector c x S N) (vector_nonneg c x hx S N) a₀)).All
      (Supported c x S N a₀) :=
  FiniteIndependentSamples.all_supported _ _

theorem slot_mass_zero (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (a₀ : V) (ω : Slot S N → V)
    (hω : Supported c x S N a₀ ω) (i : Slot S N)
    (hz : vector c x S N i (ω i) = 0) : slotMass (vector c x S N) i = 0 := by
  have he := mass_mul_normalize (vector c x S N i) (vector_nonneg c x hx S N i) a₀ (ω i)
  rw [hz] at he
  exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (hω i))

theorem selected_point_mem (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (a₀ : V) (ω : Slot S N → V)
    (hω : Supported c x S N a₀ ω) (j : ↥S)
    (hj : 0 < mass (cell c x j.val)) : c (ω (.inl j)) = j.val := by
  by_contra h
  have hz : vector c x S N (.inl j) (ω (.inl j)) = 0 := by simp [vector, cell, h]
  have hm := slot_mass_zero c x hx S N a₀ ω hω (.inl j) hz
  exact (ne_of_gt hj) hm

omit [Fintype V] [DecidableEq V] in
theorem different_slot_component_zero (c : V → J) (x : V → ℝ)
    (S : Finset J) (N : ℕ) (j : ↥S) (v : V) (hv : c v = j.val)
    (i : Slot S N) (hi : i ≠ .inl j) : vector c x S N i v = 0 := by
  cases i with
  | inl k =>
      have hkj : k.val ≠ j.val := fun he => hi (congrArg Sum.inl (Subtype.ext he))
      simp [vector, cell, hv, Ne.symm hkj]
  | inr k =>
      have hm : c v ∈ S := hv ▸ j.property
      simp only [vector, Pi.smul_apply, smul_eq_mul, ClassRepresentativeSampling.residual,
        ite_eq_left hm, mul_zero]

theorem sampled_on_selected_cell (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (a₀ : V) (ω : Slot S N → V)
    (hω : Supported c x S N a₀ ω) (j : ↥S) (v : V) (hv : c v = j.val) :
    sampledWeights (slotMass (vector c x S N)) ω v =
      if ω (.inl j) = v then mass (cell c x j.val) else 0 := by
  unfold sampledWeights
  rw [Finset.sum_eq_single (Sum.inl j)]
  · rfl
  · intro i _ hi
    by_cases hvi : ω i = v
    · rw [ite_eq_left hvi]
      apply slot_mass_zero c x hx S N a₀ ω hω i
      rw [hvi]
      exact different_slot_component_zero c x S N j v hv i hi
    · exact ite_eq_right hvi
  · simp

theorem selected_point_mass (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (a₀ : V) (ω : Slot S N → V)
    (hω : Supported c x S N a₀ ω) (j : ↥S)
    (hj : 0 < mass (cell c x j.val)) :
    sampledWeights (slotMass (vector c x S N)) ω (ω (.inl j)) = mass (cell c x j.val) := by
  rw [sampled_on_selected_cell c x hx S N a₀ ω hω j _
    (selected_point_mem c x hx S N a₀ ω hω j hj), ite_eq_left rfl]

theorem sampled_mass (c : V → J) (x : V → ℝ) (S : Finset J) (N : ℕ) (hN : 0 < N)
    (ω : Slot S N → V) :
    (∑ v, sampledWeights (slotMass (vector c x S N)) ω v) = ∑ v, x v := by
  rw [sum_sampledWeights]
  change (∑ i, ∑ v, vector c x S N i v) = _
  rw [Finset.sum_comm]
  have he := congrFun (sum_vector c x S N hN)
  apply Finset.sum_congr rfl
  intro v _
  simpa only [Finset.sum_apply] using he v

end TuranUniversality.StructuralThree.ClassSamplingSupport
