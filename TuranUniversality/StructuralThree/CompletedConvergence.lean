module

public import TuranUniversality.StructuralThree.CompletedStructuralOptimizer
public import Mathlib.Topology.Bases

@[expose] public section

/-! # Convergence on the finite completed simplex

At a unique positive-gain maximum, near-maximizing completed vectors and
their bounded coefficients both converge. This is a statement about the
finite completed model, not yet original-vertex edit stability.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators Topology
open Weighted Filter

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem continuous_joint_score (P : SaturatedPresentation S Data Components) (o : Data) :
    Continuous (fun v : ℝ × (Coord Roots Data Kinds → ℝ) => score P o v.1 v.2) := by
  have h₀ := (continuous_score P o 0).comp
    (continuous_snd : Continuous (fun v : ℝ × (Coord Roots Data Kinds → ℝ) => v.2))
  have h₁ : Continuous (fun v : ℝ × (Coord Roots Data Kinds → ℝ) => v.1*(core v.2 o)^3) := by
    unfold core
    fun_prop
  convert h₀.add h₁ using 1
  funext v
  change score P o v.1 v.2 = score P o 0 v.2+v.1*(core v.2 o)^3
  unfold score
  ring

variable [Nonempty (Roots ⊕ Kinds)]

/-- Coefficient convergence follows together with vector convergence from
compactness of the literal coefficient interval times the finite simplex. -/
theorem vector_and_coefficient_tendsto
    (P : SaturatedPresentation S Data Components) (o : Data) (κ : ℝ)
    (pstar : Coord Roots Data Kinds → ℝ) (hstar : ProbabilityWeights pstar)
    (hmax : ∀ p, ProbabilityWeights p → score P o κ p ≤ score P o κ pstar)
    (hunique : ∀ p, ProbabilityWeights p →
      (∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p) → p = pstar)
    (hgain : S.macroMaximum < score P o κ pstar)
    (p : ℕ → Coord Roots Data Kinds → ℝ) (k : ℕ → ℝ)
    (hp : ∀ n, ProbabilityWeights (p n)) (hk : ∀ n, 0 ≤ k n ∧ k n ≤ κ)
    (hs : Tendsto (fun n => score P o (k n) (p n)) atTop (𝓝 (score P o κ pstar))) :
    Tendsto p atTop (𝓝 pstar) ∧ Tendsto k atTop (𝓝 κ) := by
  have hcompact : IsCompact ((Set.Icc (0:ℝ) κ) ×ˢ
      {p : Coord Roots Data Kinds → ℝ | ProbabilityWeights p}) :=
    isCompact_Icc.prod probabilityWeights_isCompact
  have ha : 0 < core pstar o := positive_anchor_of_gain P o κ pstar hstar hgain
  have hjoint : Tendsto (fun n => (k n, p n)) atTop (𝓝 (κ, pstar)) := by
    apply hcompact.tendsto_nhds_of_unique_mapClusterPt (f := fun n => (k n, p n)) (y := (κ, pstar))
      (Eventually.of_forall fun n => ⟨hk n, hp n⟩)
    intro y hy hcluster
    obtain ⟨f, hf, hft⟩ := hcluster.tendsto_subseq
    have hcont := (continuous_joint_score P o).continuousAt.tendsto.comp hft
    have hlim := hs.comp hf.tendsto_atTop
    have heq : score P o y.1 y.2 = score P o κ pstar :=
      tendsto_nhds_unique hcont hlim
    have hm := score_mono_coefficient P o y.1 κ hy.1.2 y.2 hy.2
    have heq' : score P o κ y.2 = score P o κ pstar :=
      le_antisymm (hmax y.2 hy.2) (heq.symm ▸ hm)
    have hpoint : y.2 = pstar := hunique y.2 hy.2 (by
      intro q hq
      rw [heq']
      exact hmax q hq)
    have hcoef : y.1 = κ := by
      rw [hpoint] at heq
      unfold score at heq
      have hprod : (y.1-κ)*(core pstar o)^3 = 0 := by nlinarith only [heq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (pow_pos ha 3)))
    exact Prod.ext hcoef hpoint
  exact ⟨(continuous_snd.tendsto (κ, pstar)).comp hjoint,
    (continuous_fst.tendsto (κ, pstar)).comp hjoint⟩

end TuranUniversality.StructuralThree.CompletedProfile
