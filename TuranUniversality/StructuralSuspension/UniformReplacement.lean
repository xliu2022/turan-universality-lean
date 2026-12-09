module

public import TuranUniversality.StructuralSuspension.UniformFrames
public import TuranUniversality.Stability.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # A finite uniform threshold for common replacement frames

Failure of every positive degree tolerance and every order threshold would
give actual counterexamples of order at least `n + 1`, with degree error
`1 / (n + 1)`. Their finite vertex types may vary. The proved growing-host
replacement theorem contradicts this sequence, so a single tolerance and
order threshold works for every actual host and both bounded vertex sets.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension.Partition

open Stability

universe u

/-- One tolerance/order pair works on every finite carrier and every pair
of prescribed replacement and avoided vertex sets with the given bounds. -/
def UniformCommonFrames (F : Finset (FiniteGraph 3)) (s B K : ℕ) (d : ℝ) (N : ℕ) : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (G : RGraph V (s + 3)) (θ : V → Role s),
    Presents F G θ → N ≤ Fintype.card V → MinimumDegree G d →
    ∀ S Y : Finset V, S.card ≤ B → Y.card ≤ K →
      ∃ f : FrameVertex s → V, IsCommonFrame G θ S Y f

/-- The finite uniform replacement statement has no sequential or frame
existence assumption: all structural input is supplied by the actual
presentation and the strict inner density lower bound. -/
theorem uniform_commonFrames
    (F : Finset (FiniteGraph 3)) (s B K : ℕ)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      UniformCommonFrames.{u} F s B K
        ((s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε) N := by
  classical
  by_contra h
  simp only [UniformCommonFrames] at h
  push Not at h
  have hcounter (n : ℕ) := h (((n : ℝ) + 1)⁻¹) (by positivity) (n + 1)
  choose X decX finX G θ hθ hsize hmin S Y hS hY hbad using hcounter
  let : ∀ n, DecidableEq (X n) := decX
  let : ∀ n, Fintype (X n) := finX
  have hsize' : Tendsto (fun n => Fintype.card (X n)) atTop atTop :=
    tendsto_atTop_mono hsize (tendsto_add_atTop_nat 1)
  have heps : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdegree : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      ((s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε) *
        (Fintype.card (X n) : ℝ) ^ (s + 3 - 1) ≤ ((G n).degree v : ℝ) := by
    intro ε hε
    filter_upwards [(tendsto_order.mp heps).2 ε hε] with n hn v
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hn.le _)
      (pow_nonneg (Nat.cast_nonneg _) _)).trans (hmin n v)
  obtain ⟨n, hn⟩ := (eventually_commonFrame_of_minimum_degree_growing
    F G θ hθ hμ₀ hμ hsize' hdegree S Y B K hS hY).exists
  obtain ⟨f, hf⟩ := hn
  exact hbad n f hf

end TuranUniversality.StructuralSuspension.Partition
