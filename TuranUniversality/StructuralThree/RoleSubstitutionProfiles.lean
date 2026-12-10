module

public import TuranUniversality.StructuralThree.RoleSubstitution
public import TuranUniversality.Structural.SamplingProducts

@[expose] public section

/-! # A continuous phase-profile map retaining the full inner profile

A finite sum over role assignments defines each output coordinate from
ordinary inner homomorphism densities. The error for genuine finite substitutions
is bounded by the actual collision probability of the inner sample.
-/

namespace TuranUniversality.StructuralThree.RoleSubstitution

open Density
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Roles : Type u} {U : Type v} {V : Type w}
  [Fintype Roles] [DecidableEq Roles] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

noncomputable def coordinate (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (z : Roles → ℝ) (W : RGraph U 3 → ℝ) : ℝ :=
  weightedMean z (fun θ => truth (OuterCompatible P o H θ) * W (requiredGraph P H θ))

theorem continuous_coordinate (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) :
    Continuous (fun p : (Roles → ℝ) × (RGraph U 3 → ℝ) => coordinate P o H p.1 p.2) := by
  unfold coordinate weightedMean productWeight
  fun_prop

theorem coordinate_sample_formula (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (J : RGraph V 3) (z : Roles → ℝ) (a : V → ℝ) :
    coordinate P o H z (fun K => K.weightedHomDensity J a) =
      weightedMean z (fun θ => weightedMean a (fun f =>
        truth (Compatible P o H θ (J.inverseImage f)))) := by
  unfold coordinate
  apply weightedMean_congr
  intro θ
  simp only [RGraph.weightedHomDensity]
  rw [← weightedMean_const_mul]
  apply weightedMean_congr
  intro f
  simp only [RGraph.homIndicator,truth,compatible_inverseImage_iff]
  by_cases ho : OuterCompatible P o H θ <;>
    by_cases hi : (requiredGraph P H θ).IsHom J f <;> simp [ho,hi]

theorem coordinate_error (P : FiniteRolePattern Roles 3) (o : Roles)
    (H : RGraph U 3) (J : RGraph V 3) (z : Roles → ℝ) (a : V → ℝ)
    (hz : ProbabilityWeights z) (ha : ProbabilityWeights a) :
    |H.weightedHomDensity (graph P o J) (fun v => z v.1*a v.2) -
      coordinate P o H z (fun K => K.weightedHomDensity J a)| ≤
      (Fintype.card U : ℝ)^2 * ∑ v, (a v)^2 := by
  let μ : Roles × V → ℝ := fun v => z v.1*a v.2
  let A : (U → Roles × V) → ℝ := H.homIndicator (graph P o J)
  let C : (U → Roles × V) → ℝ := fun f =>
    truth (Compatible P o H (fun u => (f u).1) (J.inverseImage (fun u => (f u).2)))
  have hμ : ProbabilityWeights μ := probabilityWeights_product z a hz ha
  have hC : coordinate P o H z (fun K => K.weightedHomDensity J a) = weightedMean μ C := by
    rw [coordinate_sample_formula, weightedMean_product]
  change |weightedMean μ A - coordinate P o H z (fun K => K.weightedHomDensity J a)| ≤ _
  rw [hC]
  apply (weightedMean_abs_sub_le μ hμ.1 A C).trans
  calc
    _ ≤ weightedMean μ (fun f : U → Roles × V =>
        truth (¬ Function.Injective (fun u => (f u).2))) := by
      apply weightedMean_mono μ hμ.1
      intro f
      by_cases hf : Function.Injective (fun u => (f u).2)
      · have hh := isHom_sample_iff P o H J (fun u => (f u).1) (fun u => (f u).2) hf
        have heq : (fun u => ((f u).1,(f u).2)) = f := by funext u; exact Prod.eta _
        rw [heq] at hh
        simp only [A,C,RGraph.homIndicator,truth,hh,sub_self,abs_zero,hf,not_true_eq_false,ite_false]
        exact le_rfl
      · have h1 := H.homIndicator_nonneg (graph P o J) f
        have h2 := H.homIndicator_le_one (graph P o J) f
        have h3 := truth_nonneg (Compatible P o H (fun u => (f u).1)
          (J.inverseImage (fun u => (f u).2)))
        have h4 : C f ≤ 1 := by dsimp [C,truth]; split <;> norm_num
        simp only [hf,not_false_eq_true,truth_true]
        exact abs_le.mpr ⟨by dsimp [A,C]; linarith, by dsimp [A,C] at *; linarith⟩
    _ = weightedMean a (fun f : U → V => truth (¬ Function.Injective f)) := by
      rw [weightedMean_product]
      exact weightedMean_const (A := U) z hz.2
        (weightedMean a (fun f : U → V => truth (¬ Function.Injective f)))
    _ ≤ _ := weightedMean_collision_le a ha

noncomputable def phaseMap (P : FiniteRolePattern Roles 3) (o : Roles)
    (z : Roles → ℝ) (W : SetFamily.Profile 3) : SetFamily.Profile 3 :=
  fun H => coordinate P o H.2 z (fun K => W ⟨H.1,K⟩)

theorem continuous_phaseMap (P : FiniteRolePattern Roles 3) (o : Roles) :
    Continuous (fun p : (Roles → ℝ) × SetFamily.Profile 3 => phaseMap P o p.1 p.2) := by
  apply continuous_pi
  intro H
  unfold phaseMap coordinate weightedMean productWeight
  fun_prop

end TuranUniversality.StructuralThree.RoleSubstitution
