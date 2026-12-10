module

public import TuranUniversality.StructuralThree.CompletedAnchor

@[expose] public section

/-! # Physical cross-term bounds on the completed simplex

The root blocks are disjoint actual fibers. Cauchy--Schwarz is applied to
the actual polarization of every matching/star form, and the remaining
inequality is an explicit scalar bound.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted PhysicalPolarization

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

noncomputable def totalDefect (P : SaturatedPresentation S Data Components) (x : Data → ℝ) : ℝ :=
  ∑ e, (P.relation e).defect x

omit [DecidableEq Modules] in
theorem totalDefect_nonneg (P : SaturatedPresentation S Data Components) (x : Data → ℝ) :
    0 ≤ totalDefect P x := Finset.sum_nonneg fun e _ => (P.relation e).defect_nonneg x

omit [DecidableEq Modules] in
theorem totalDefect_midpoint_le (P : SaturatedPresentation S Data Components) (x y : Data → ℝ) :
    totalDefect P (MacroPolarization.midpoint x y) ≤ (totalDefect P x+totalDefect P y)/2 := by
  unfold totalDefect
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun e _ => defect_midpoint_le (P.relation e) x y

omit [Fintype Data] [DecidableEq Data] [Fintype Components] [Fintype Kinds] in
theorem sum_moduleWeight_le (z : Roots → ℝ) (hz : ∀ r, 0 ≤ z r) :
    (∑ e, S.moduleWeight z e) ≤ ∑ r, z r := by
  simp only [ScalarData.moduleWeight, ScalarData.moduleRoots, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  cases S.rootBlock r with
  | none => simpa using hz r
  | some e => simp

omit [Fintype Data] [DecidableEq Data] [Fintype Components] [Fintype Kinds] in
theorem sum_moduleWeight_sq_le (z : Roots → ℝ) (L : ℕ)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    (∑ e, (S.moduleWeight z e)^2) ≤ (L:ℝ)*(∑ r, (z r)^2) := by
  have he (e : Modules) : (S.moduleWeight z e)^2 ≤
      (L:ℝ)*S.moduleWeight (fun r => (z r)^2) e := by
    have hc : (∑ r ∈ S.moduleRoots e, z r)^2 ≤
        ((S.moduleRoots e).card : ℝ)*(∑ r ∈ S.moduleRoots e, (z r)^2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (S.moduleRoots e) (fun _ => (1:ℝ)) z
    have hcard : ((S.moduleRoots e).card : ℝ) ≤ L := by exact_mod_cast hL e
    have hnon : 0 ≤ ∑ r ∈ S.moduleRoots e, (z r)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hc.trans (mul_le_mul_of_nonneg_right hcard hnon)
  calc
    _ ≤ ∑ e, (L:ℝ)*S.moduleWeight (fun r => (z r)^2) e := Finset.sum_le_sum fun e _ => he e
    _ = (L:ℝ)*(∑ e, S.moduleWeight (fun r => (z r)^2) e) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_moduleWeight_le _ (fun r => sq_nonneg (z r))) (by positivity)

theorem cross_sq_le (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x h : Data → ℝ) :
    (∑ e, S.moduleWeight z e*polar (P.relation e) x h)^2 ≤
      (∑ e, (S.moduleWeight z e)^2)*totalDefect P x*totalDefect P h := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset Modules)
    (f := fun e => (S.moduleWeight z e)^2*(P.relation e).defect x)
    (g := fun e => (P.relation e).defect h)
    (r := fun e => S.moduleWeight z e*polar (P.relation e) x h)
    (fun e _ => mul_nonneg (sq_nonneg _) ((P.relation e).defect_nonneg x))
    (fun e _ => (P.relation e).defect_nonneg h)
    (fun e _ => by
      have hb := mul_le_mul_of_nonneg_left (polar_sq_le (P.relation e) x h)
        (sq_nonneg (S.moduleWeight z e))
      nlinarith only [hb])
  have hx (e : Modules) : (P.relation e).defect x ≤ totalDefect P x :=
    Finset.single_le_sum (fun j _ => (P.relation j).defect_nonneg x) (Finset.mem_univ e)
  have hs : (∑ e, (S.moduleWeight z e)^2*(P.relation e).defect x) ≤
      (∑ e, (S.moduleWeight z e)^2)*totalDefect P x := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hx e) (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right hs (totalDefect_nonneg P h))

theorem cross_sq_le_of_bound (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x h : Data → ℝ) (L : ℕ) (K : ℝ)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) (hK : totalDefect P x ≤ K) :
    (∑ e, S.moduleWeight z e*polar (P.relation e) x h)^2 ≤
      (L:ℝ)*(∑ r, (z r)^2)*K*totalDefect P h := by
  apply (cross_sq_le P z x h).trans
  apply mul_le_mul_of_nonneg_right _ (totalDefect_nonneg P h)
  exact mul_le_mul (sum_moduleWeight_sq_le z L hL) hK (totalDefect_nonneg P x)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Explicit Young bound with the constants used by the midpoint proof. -/
theorem cross_young (X Y γ c : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hγ : 0 ≤ γ)
    (hc : c^2 ≤ γ*X*Y/16) : |c|/4 ≤ X/64+γ*Y/16 := by
  have ht : 0 ≤ X/16+γ*Y/4 := by positivity
  have hs : c^2 ≤ (X/16+γ*Y/4)^2 := by
    nlinarith only [hc, sq_nonneg (X/16-γ*Y/4)]
  have hab : |c| ≤ X/16+γ*Y/4 := by
    exact (sq_le_sq₀ (abs_nonneg _) ht).mp (by simpa only [sq_abs] using hs)
  linarith only [hab]

end TuranUniversality.StructuralThree.CompletedProfile
