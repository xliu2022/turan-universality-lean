module

public import TuranUniversality.StructuralThree.ClockedSamplingGoodProbability
public import TuranUniversality.StructuralThree.FiniteCoupling

@[expose] public section

/-! # The actual covered, high-score sampling event

The event is tested under the original independent law, without
conditioning it.  Its failure probability is bounded by the sum of the
actual coverage failure and the actual score-deficit probability.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingEvents

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v
variable (p : Parameters) (β : BinaryWord) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (N : ℕ)

def Good (a₀ : Data) (δ : ℝ) (ω : Slot S N → Data) : Prop :=
  Supported p H x c S N a₀ ω ∧ Covered p H x c S N ω ∧
    ClockedClosedCore.densityScore p β - δ ≤ score p H x c S N ω

theorem failure_le (hx : ProbabilityWeights x) (a₀ : Data) (δ : ℝ) :
    FiniteCoupling.failure (distribution p H x c S N hx a₀) (Good p β H x c S N a₀ δ) ≤
      (distribution p H x c S N hx a₀).expect
        (IndependentSampleCoverage.failure (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
          (slotMass (vectors p H x c S N))) +
        (distribution p H x c S N hx a₀).badMass (score p H x c S N)
          (ClockedClosedCore.densityScore p β) δ := by
  have h := FiniteLaw.expect_mono ((all_supported p H x c S N hx a₀).imp (fun ω hω => show
      FiniteCoupling.bad (Good p β H x c S N a₀ δ) ω ≤
        IndependentSampleCoverage.failure (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
          (slotMass (vectors p H x c S N)) ω +
        (if score p H x c S N ω < ClockedClosedCore.densityScore p β - δ then 1 else 0) from by
    by_cases hc : Covered p H x c S N ω
    · by_cases hs : ClockedClosedCore.densityScore p β - δ ≤ score p H x c S N ω
      · have hg : Good p β H x c S N a₀ δ ω := ⟨hω, hc, hs⟩
        simp only [FiniteCoupling.bad, ite_eq_left hg,
          IndependentSampleCoverage.failure, show IndependentSampleCoverage.Covered _ _ ω from hc,
          not_lt.mpr hs, ite_false, ite_true, add_zero, le_refl]
      · have hl := lt_of_not_ge hs
        have hg : ¬ Good p β H x c S N a₀ δ ω := fun h => hs h.2.2
        simp only [FiniteCoupling.bad, ite_eq_right hg,
          IndependentSampleCoverage.failure, show IndependentSampleCoverage.Covered _ _ ω from hc,
          ite_true, hl, zero_add, le_refl]
    · have hcn : ¬ IndependentSampleCoverage.Covered
        (RootShadow.Adjacent (ClockedRawLaw.outerGraph p H))
        (slotMass (vectors p H x c S N)) ω := hc
      have hg : ¬ Good p β H x c S N a₀ δ ω := fun h => hc h.2.1
      simp only [FiniteCoupling.bad, ite_eq_right hg, ite_false,
        IndependentSampleCoverage.failure, hcn]
      split_ifs <;> norm_num))
  simpa only [FiniteCoupling.failure, FiniteLaw.expect_add, FiniteLaw.badMass] using h

theorem good_probability_eq (hx : ProbabilityWeights x) (a₀ : Data) (δ : ℝ) :
    (distribution p H x c S N hx a₀).expect
      (fun ω => if Good p β H x c S N a₀ δ ω then 1 else 0) =
        1 - FiniteCoupling.failure (distribution p H x c S N hx a₀) (Good p β H x c S N a₀ δ) := by
  calc
    _ = (distribution p H x c S N hx a₀).expect
        (fun ω => 1 - FiniteCoupling.bad (Good p β H x c S N a₀ δ) ω) := by
      apply FiniteLaw.expect_congr
      apply FiniteLaw.all_of_forall
      intro ω
      unfold FiniteCoupling.bad
      split_ifs <;> norm_num
    _ = _ := by rw [FiniteLaw.expect_sub, FiniteLaw.expect_const]; rfl

omit β in
theorem residual_mass_le_one (hx : ProbabilityWeights x) :
    mass (residual (classMap p H c) (dataWeights p x) S) ≤ 1 := by
  have hd : (∑ a : Data, dataWeights p x a) ≤ 1 := by
    have hs : (∑ r, x (.inl r)) + (∑ a : Data, dataWeights p x a) = 1 := by
      simpa only [Fintype.sum_sum_type, dataWeights] using hx.2
    have hr : 0 ≤ ∑ r, x (.inl r) := Finset.sum_nonneg (fun r _ => hx.1 (.inl r))
    linarith
  apply le_trans _ hd
  apply Finset.sum_le_sum
  intro a _
  unfold ClassRepresentativeSampling.residual
  split_ifs
  · exact hx.1 (.inr a)
  · exact le_rfl

omit β in
theorem residual_slot_mass (i : Fin N) :
    slotMass (vectors p H x c S N) (.inr i) =
      mass (residual (classMap p H c) (dataWeights p x) S) / N := by
  change mass ((N : ℝ)⁻¹ • residual (classMap p H c) (dataWeights p x) S) = _
  simp only [mass, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

omit β in
theorem residual_slot_le (hx : ProbabilityWeights x) (i : Fin N) :
    slotMass (vectors p H x c S N) (.inr i) ≤ 1 / N := by
  rw [residual_slot_mass]
  exact div_le_div_of_nonneg_right (residual_mass_le_one p H x c S hx) (Nat.cast_nonneg N)

end TuranUniversality.StructuralThree.ClockedSamplingEvents
