module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-! # A common positive scale closes the finite-template error budget

The conservative budget keeps the entire maximum term.  Both forms with
an additional factor of one half are therefore covered.  Continuity at
zero supplies positive parameters independent of the finite host size.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteTemplateErrorBudget

open Filter
open scoped Topology

def error (C a q : ℝ) : ℝ :=
  2*a+(C+1)*q+max (q^2/256+q/32) (a+Real.sqrt a)+q/8

def halfMaxError (C a q : ℝ) : ℝ :=
  2*a+(C+1)*q+max (q^2/256+q/32) (a+Real.sqrt a)/2+q/8

def maxHalfError (C a q : ℝ) : ℝ :=
  2*a+(C+1)*q+max (q^2/256+q/32) ((a+Real.sqrt a)/2)+q/8

@[simp] theorem error_zero (C : ℝ) : error C 0 0 = 0 := by simp [error]

theorem continuous_diagonal (C : ℝ) : Continuous (fun s => error C s s) := by
  unfold error
  fun_prop

theorem diagonal_tendsto_zero (C : ℝ) :
    Tendsto (fun s => error C s s) (𝓝 0) (𝓝 0) := by
  simpa only [error_zero] using (continuous_diagonal C).tendsto 0

theorem halfMaxError_le (C a q : ℝ) (ha : 0 ≤ a) : halfMaxError C a q ≤ error C a q := by
  have hm : 0 ≤ max (q^2/256+q/32) (a+Real.sqrt a) :=
    (add_nonneg ha (Real.sqrt_nonneg a)).trans (le_max_right _ _)
  unfold halfMaxError error
  linarith

theorem maxHalfError_le (C a q : ℝ) (ha : 0 ≤ a) : maxHalfError C a q ≤ error C a q := by
  have hh : (a+Real.sqrt a)/2 ≤ a+Real.sqrt a := by nlinarith [Real.sqrt_nonneg a]
  have hm := max_le_max (le_refl (q^2/256+q/32)) hh
  unfold maxHalfError error
  linarith

/-- A single positive scale works simultaneously for both small
parameters and for the independent reference-probability restriction. -/
theorem exists_scale (C E : ℝ) (hC : 0 ≤ C) (hE : 0 < E) :
    ∃ s : ℝ,0 < s ∧ s ≤ 1 ∧ s < 1/(C+1) ∧ (C+1)*s < 1 ∧ error C s s < E/2 := by
  let a : ℕ → ℝ := fun n => 1/(n+1)
  have ha (n) : 0 < a n := by dsimp [a]; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hC1 : 0 < C+1 := by linarith
  have hbound : 0 < 1/(C+1) := one_div_pos.mpr hC1
  have hs1 : ∀ᶠ n in atTop,a n < 1 := (tendsto_order.mp ht).2 _ (by norm_num)
  have hsC : ∀ᶠ n in atTop,a n < 1/(C+1) := (tendsto_order.mp ht).2 _ hbound
  have he : ∀ᶠ n in atTop,error C (a n) (a n) < E/2 :=
    (tendsto_order.mp ((diagonal_tendsto_zero C).comp ht)).2 _ (by linarith)
  obtain ⟨n,h1,hc,he⟩ := (hs1.and (hsC.and he)).exists
  refine ⟨a n,ha n,h1.le,hc,?_,he⟩
  calc
    (C+1)*a n < (C+1)*(1/(C+1)) := mul_lt_mul_of_pos_left hc hC1
    _ = 1 := by simp [div_eq_mul_inv,ne_of_gt hC1]

theorem exists_parameters (C E : ℝ) (hC : 0 ≤ C) (hE : 0 < E) :
    ∃ a : ℝ,0 < a ∧ ∃ q : ℝ,0 < q ∧ q ≤ 1 ∧ (C+1)*q < 1 ∧ error C a q < E/2 := by
  obtain ⟨s,hs,hs1,_,hsC,he⟩ := exists_scale C E hC hE
  exact ⟨s,hs,s,hs,hs1,hsC,he⟩

theorem exists_half_max_budget (C E : ℝ) (hC : 0 ≤ C) (hE : 0 < E) :
    ∃ a : ℝ,0 < a ∧ ∃ q : ℝ,0 < q ∧ q ≤ 1 ∧ (C+1)*q < 1 ∧
      2*a+(C+1)*q+max (q^2/256+q/32) (a+Real.sqrt a)/2+q/8 < E/2 := by
  obtain ⟨a,ha,q,hq,hq1,hqC,he⟩ := exists_parameters C E hC hE
  exact ⟨a,ha,q,hq,hq1,hqC,(halfMaxError_le C a q ha.le).trans_lt he⟩

theorem exists_max_half_budget (C E : ℝ) (hC : 0 ≤ C) (hE : 0 < E) :
    ∃ a : ℝ,0 < a ∧ ∃ q : ℝ,0 < q ∧ q ≤ 1 ∧ (C+1)*q < 1 ∧
      2*a+(C+1)*q+max (q^2/256+q/32) ((a+Real.sqrt a)/2)+q/8 < E/2 := by
  obtain ⟨a,ha,q,hq,hq1,hqC,he⟩ := exists_parameters C E hC hE
  exact ⟨a,ha,q,hq,hq1,hqC,(maxHalfError_le C a q ha.le).trans_lt he⟩

end TuranUniversality.StructuralThree.FiniteTemplateErrorBudget
