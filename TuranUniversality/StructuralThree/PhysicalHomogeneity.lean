module

public import TuranUniversality.StructuralThree.AmbiguousModel
public import TuranUniversality.StructuralThree.AmbiguityHomogeneity

@[expose] public section

/-! # Scaling the actual physical relations

Every physical defect is the specified finite sum of squares. Scaling the
data weights therefore scales each defect quadratically and the actual
root-weighted defect cubically. All identities allow signed weights.
-/

namespace TuranUniversality.StructuralThree.PhysicalHomogeneity

open scoped BigOperators
open Weighted AmbiguityHomogeneity

universe u v w t c

theorem typePartition_mass_scale {Data : Type u} [DecidableEq Data]
    {Kinds : Type v} [Fintype Kinds] {I : Finset Data}
    (P : TypePartition I Kinds) (x : Data → ℝ) (a : ℝ) :
    P.mass (fun d => a * x d) = fun A => a * P.mass x A := by
  funext A
  simp only [TypePartition.mass, Finset.mul_sum]

theorem matchingDefect_scale {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
    {X : Finset A} {Y : Finset B} (D : PartialMatching X Y)
    (x : A → ℝ) (y : B → ℝ) (a : ℝ) :
    D.defect (fun i => a * x i) (fun j => a * y j) = a ^ 2 * D.defect x y := by
  simp only [PartialMatching.defect, ← mul_sub, mul_pow, ← Finset.mul_sum]
  ring

theorem starDefect_scale {Data : Type u} [DecidableEq Data]
    {Components : Type v} [Fintype Components] {X Y : Finset Data}
    (T : StarForest X Y Components) (x : Data → ℝ) (a : ℝ) :
    T.defect (fun d => a * x d) = a ^ 2 * T.defect x := by
  unfold StarForest.defect
  rw [typePartition_mass_scale, typePartition_mass_scale]
  simp only [← mul_sub, mul_pow, ← Finset.mul_sum]

theorem relationDefect_scale {Data : Type u} {Kinds : Type v} [DecidableEq Data]
    [Fintype Kinds] [DecidableEq Kinds] {I : Finset Data}
    {M : ModuleData Kinds} {P : TypePartition I Kinds}
    {Components : Type w} [Fintype Components]
    (R : ModuleRelation M P Components) (x : Data → ℝ) (a : ℝ) :
    R.defect (fun d => a * x d) = a ^ 2 * R.defect x := by
  cases R with
  | matching D => exact matchingDefect_scale D x x a
  | time T => exact starDefect_scale T x a

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem weightedDefect_scale (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (a : ℝ) :
    P.weightedDefect (fun r => a * z r) (fun d => a * x d) =
      a ^ 3 * P.weightedDefect z x := by
  unfold SaturatedPresentation.weightedDefect
  simp_rw [moduleWeight_scale, relationDefect_scale]
  have hsum : (∑ e, (a * S.moduleWeight z e) * (a ^ 2 * (P.relation e).defect x)) =
      a ^ 3 * ∑ e, S.moduleWeight z e * (P.relation e).defect x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsum]
  ring

theorem commonCodeCoefficient_scale (C : CodeSystem Roots Kinds)
    (z : Roots → ℝ) (I : Finset Kinds) (a : ℝ) :
    commonCodeCoefficient C (fun r => a * z r) I =
      a ^ 2 * commonCodeCoefficient C z I := by
  unfold commonCodeCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  simp only [Finset.prod_mul_distrib, Finset.prod_const, hcard]

end TuranUniversality.StructuralThree.PhysicalHomogeneity
