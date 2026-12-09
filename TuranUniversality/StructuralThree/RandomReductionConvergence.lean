module

public import TuranUniversality.StructuralThree.FiniteLawTransfer
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # Near-extremal consequences of finite random reduction

The outcome type may change with the sample index. These are consequences
of finite reductions, not a passage to an infinite hypergraph limit: the
score, expectation identities, and terminal estimates remain explicit.
-/

open Filter
open scoped Topology

namespace TuranUniversality.StructuralThree.RandomReductionConvergence

universe u
variable {α : ℕ → Type u}

theorem expected_deficit_tendsto_zero
    (μ : (n : ℕ) → FiniteLaw (α n)) (P : (n : ℕ) → α n → ℝ)
    (P₀ : ℕ → ℝ) (F : ℝ)
    (hP : ∀ n, (μ n).All (fun a => P n a ≤ F))
    (hscore : ∀ n, P₀ n ≤ (μ n).expect (P n))
    (hlim : Tendsto P₀ atTop (𝓝 F)) :
    Tendsto (fun n => (μ n).expect (fun a => F - P n a)) atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => F - P₀ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F)).sub hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun n => ((μ n).expect_deficit (P n) (P₀ n) F (hP n) (hscore n)).1)
    (fun n => ((μ n).expect_deficit (P n) (P₀ n) F (hP n) (hscore n)).2)

theorem badMass_tendsto_zero
    (μ : (n : ℕ) → FiniteLaw (α n)) (P : (n : ℕ) → α n → ℝ)
    (P₀ : ℕ → ℝ) (F B η : ℝ)
    (hη : 0 < η) (hFB : B ≤ F)
    (hP : ∀ n, (μ n).All (fun a => P n a ≤ F))
    (hscore : ∀ n, P₀ n ≤ (μ n).expect (P n))
    (hlim : Tendsto P₀ atTop (𝓝 F)) :
    Tendsto (fun n => (μ n).badMass (P n) B η) atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => (F - P₀ n) / η) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := F)).sub hlim).div_const η
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun n => (μ n).badMass_nonneg (P n) B η)
    (fun n => (μ n).badMass_le_deficit (P n) (P₀ n) F B η
      hη hFB (hP n) (hscore n))

/-- In particular an ambiguity penalty at every terminal presentation makes
the original ambiguous masses vanish along a near-extremal sequence. -/
theorem mass_tendsto_zero
    (μ : (n : ℕ) → FiniteLaw (α n)) (P w : (n : ℕ) → α n → ℝ)
    (P₀ w₀ : ℕ → ℝ) (F c : ℝ) (hc : 0 < c)
    (hw : ∀ n, (μ n).All (fun a => 0 ≤ w n a))
    (hscore : ∀ n, P₀ n ≤ (μ n).expect (P n))
    (hmass : ∀ n, (μ n).expect (w n) = w₀ n)
    (hterminal : ∀ n, (μ n).All (fun a => c * w n a ≤ F - P n a))
    (hlim : Tendsto P₀ atTop (𝓝 F)) :
    Tendsto w₀ atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => (F - P₀ n) / c) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := F)).sub hlim).div_const c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
  · intro n
    rw [← hmass n]
    exact FiniteLaw.expect_nonneg (hw n)
  · intro n
    exact (μ n).mass_le_deficit (P n) (w n) (P₀ n) F c (w₀ n)
      hc (hscore n) (hmass n) (hterminal n)

/-- Any strictly wider category interval eventually contains the original
expected category masses. This supplies the strict margins used in V5. -/
theorem eventually_category_bounds
    (μ : (n : ℕ) → FiniteLaw (α n)) (P Y : (n : ℕ) → α n → ℝ)
    (P₀ : ℕ → ℝ) (F B η L U Lout Uout : ℝ)
    (hη : 0 < η) (hFB : B ≤ F) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hLL : Lout < L) (hUU : U < Uout)
    (hP : ∀ n, (μ n).All (fun a => P n a ≤ F))
    (hscore : ∀ n, P₀ n ≤ (μ n).expect (P n))
    (hY : ∀ n, (μ n).All (fun a => 0 ≤ Y n a ∧ Y n a ≤ 1))
    (hnear : ∀ n, (μ n).All (fun a => B - η ≤ P n a →
      L ≤ Y n a ∧ Y n a ≤ U))
    (hlim : Tendsto P₀ atTop (𝓝 F)) :
    ∀ᶠ n in atTop, Lout < (μ n).expect (Y n) ∧ (μ n).expect (Y n) < Uout := by
  have hδ : Tendsto (fun n => (F - P₀ n) / η) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := F)).sub hlim).div_const η
  have hlo : Tendsto (fun n => L * (1 - (F - P₀ n) / η)) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ)
  have hhi : Tendsto (fun n => U + (F - P₀ n) / η) atTop (𝓝 U) := by
    simpa using (tendsto_const_nhds (x := U)).add hδ
  filter_upwards [Filter.Tendsto.eventually_const_lt hLL hlo,
    Filter.Tendsto.eventually_lt_const hUU hhi] with n hnlo hnhi
  have hb := (μ n).category_expect_bounds_of_deficit (P n) (Y n)
    (P₀ n) F B η L U hη hFB (hP n) (hscore n) hL hU (hY n) (hnear n)
  exact ⟨hnlo.trans_le hb.1, hb.2.trans_lt hnhi⟩

end TuranUniversality.StructuralThree.RandomReductionConvergence
