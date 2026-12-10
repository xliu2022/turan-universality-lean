module

public import TuranUniversality.StructuralThree.PhysicalHomogeneity
public import TuranUniversality.StructuralThree.MacroPolarization
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! # Polarization of the actual physical defects

The bilinear terms are finite sums of products of the actual matching and
star errors. Their affine identities, Cauchy--Schwarz inequality, midpoint
identity and invariance under kernel shifts are proved from those sums.
-/

namespace TuranUniversality.StructuralThree.PhysicalPolarization

open scoped BigOperators
open Weighted

universe u v w

private theorem sum_sq_affine {ι : Type u} (I : Finset ι) (f g : ι → ℝ) (t : ℝ) :
    (∑ i ∈ I, (f i + t * g i)^2) =
      (∑ i ∈ I, (f i)^2) + 2*t*(∑ i ∈ I, f i*g i) + t^2*(∑ i ∈ I, (g i)^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sum_sq_midpoint {ι : Type u} (I : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ I, ((f i + g i)/2)^2) =
      ((∑ i ∈ I, (f i)^2) + (∑ i ∈ I, (g i)^2))/2 -
        (∑ i ∈ I, (g i-f i)^2)/4 := by
  simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {Data : Type u} {Kinds : Type v} [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] {I : Finset Data}
  {M : ModuleData Kinds} {P : TypePartition I Kinds}
  {Components : Type w} [Fintype Components]

noncomputable def polar (R : ModuleRelation M P Components) (x y : Data → ℝ) : ℝ :=
  match R with
  | .matching D =>
      (∑ p ∈ D.pairs, (x p.1-x p.2)*(y p.1-y p.2)) +
        (∑ i ∈ M.leftVertices P \ D.leftMatched, x i*y i) +
        (∑ i ∈ M.rightVertices P \ D.rightMatched, x i*y i)
  | .time T =>
      ∑ k, (T.centers.mass x k-T.leaves.mass x k)*
        (T.centers.mass y k-T.leaves.mass y k)

theorem polar_comm (R : ModuleRelation M P Components) (x y : Data → ℝ) :
    polar R x y = polar R y x := by
  cases R <;> simp only [polar, mul_comm]

theorem defect_affine (R : ModuleRelation M P Components) (x y : Data → ℝ) (t : ℝ) :
    R.defect (fun i => x i+t*y i) = R.defect x+2*t*polar R x y+t^2*R.defect y := by
  cases R with
  | matching D =>
    simp only [ModuleRelation.defect, PartialMatching.defect, polar]
    have h : ∀ i j, x i+t*y i-(x j+t*y j) = (x i-x j)+t*(y i-y j) := by
      intros
      ring
    simp_rw [h]
    rw [sum_sq_affine, sum_sq_affine, sum_sq_affine]
    ring
  | time T =>
    simp only [ModuleRelation.defect, StarForest.defect, polar]
    have h (Q : Finset Data) : (∑ i ∈ Q, (x i+t*y i)) =
        (∑ i ∈ Q, x i)+t*(∑ i ∈ Q, y i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hmass : ∀ k, T.centers.mass (fun i => x i+t*y i) k-
        T.leaves.mass (fun i => x i+t*y i) k =
        (T.centers.mass x k-T.leaves.mass x k)+
          t*(T.centers.mass y k-T.leaves.mass y k) := by
      intro k
      simp only [TypePartition.mass, h]
      ring
    simp_rw [hmass]
    exact sum_sq_affine Finset.univ _ _ t

theorem polar_sq_le (R : ModuleRelation M P Components) (x y : Data → ℝ) :
    (polar R x y)^2 ≤ R.defect x*R.defect y := by
  have hn (t : ℝ) : 0 ≤ R.defect y*(t*t)+(2*polar R x y)*t+R.defect x := by
    have h := R.defect_nonneg (fun i => x i+t*y i)
    rw [defect_affine] at h
    nlinarith only [h]
  have h := discrim_le_zero hn
  unfold discrim at h
  nlinarith only [h]

theorem polar_eq_zero_of_kernel (R : ModuleRelation M P Components) (x φ : Data → ℝ)
    (hφ : R.defect φ = 0) : polar R x φ = 0 := by
  have h := polar_sq_le R x φ
  rw [hφ, mul_zero] at h
  nlinarith [sq_nonneg (polar R x φ)]

theorem defect_kernel_shift (R : ModuleRelation M P Components) (x φ : Data → ℝ)
    (hφ : R.defect φ = 0) (t : ℝ) :
    R.defect (fun i => x i+t*φ i) = R.defect x := by
  rw [defect_affine, polar_eq_zero_of_kernel R x φ hφ, hφ]
  ring

theorem defect_midpoint (R : ModuleRelation M P Components) (x y : Data → ℝ) :
    R.defect (MacroPolarization.midpoint x y) =
      (R.defect x+R.defect y)/2-R.defect (MacroPolarization.direction x y)/4 := by
  change R.defect (fun i => (x i+y i)/2) =
    (R.defect x+R.defect y)/2-R.defect (fun i => y i-x i)/4
  cases R with
  | matching D =>
    simp only [ModuleRelation.defect, PartialMatching.defect]
    have h : ∀ i j, (x i+y i)/2-(x j+y j)/2 = ((x i-x j)+(y i-y j))/2 := by
      intros
      ring
    have h' : ∀ i j, (y i-x i)-(y j-x j) = (y i-y j)-(x i-x j) := by
      intros
      ring
    simp_rw [h, h']
    rw [sum_sq_midpoint, sum_sq_midpoint, sum_sq_midpoint]
    ring
  | time T =>
    simp only [ModuleRelation.defect, StarForest.defect]
    have hm : ∀ k, T.centers.mass (fun i => (x i+y i)/2) k-
        T.leaves.mass (fun i => (x i+y i)/2) k =
        ((T.centers.mass x k-T.leaves.mass x k)+
          (T.centers.mass y k-T.leaves.mass y k))/2 := by
      intro k
      simp only [TypePartition.mass, ← Finset.sum_div, Finset.sum_add_distrib]
      ring
    have hd : ∀ k, T.centers.mass (fun i => y i-x i) k-
        T.leaves.mass (fun i => y i-x i) k =
        (T.centers.mass y k-T.leaves.mass y k)-
          (T.centers.mass x k-T.leaves.mass x k) := by
      intro k
      simp only [TypePartition.mass, Finset.sum_sub_distrib]
      ring
    simp_rw [hm, hd]
    exact sum_sq_midpoint Finset.univ _ _

theorem defect_midpoint_le (R : ModuleRelation M P Components) (x y : Data → ℝ) :
    R.defect (MacroPolarization.midpoint x y) ≤ (R.defect x+R.defect y)/2 := by
  rw [defect_midpoint]
  exact sub_le_self _ (div_nonneg (R.defect_nonneg _) (by norm_num))

theorem polar_midpoint_direction (R : ModuleRelation M P Components) (x y : Data → ℝ) :
    polar R (MacroPolarization.midpoint x y) (MacroPolarization.direction x y) =
      (R.defect y-R.defect x)/2 := by
  have hx : (fun i => MacroPolarization.midpoint x y i+
      (-1/2:ℝ)*MacroPolarization.direction x y i) = x := by
    funext i
    simp only [MacroPolarization.midpoint, MacroPolarization.direction]
    ring
  have hy : (fun i => MacroPolarization.midpoint x y i+
      (1/2:ℝ)*MacroPolarization.direction x y i) = y := by
    funext i
    simp only [MacroPolarization.midpoint, MacroPolarization.direction]
    ring
  have h₀ := defect_affine R (MacroPolarization.midpoint x y)
    (MacroPolarization.direction x y) (-1/2)
  have h₁ := defect_affine R (MacroPolarization.midpoint x y)
    (MacroPolarization.direction x y) (1/2)
  rw [hx] at h₀
  rw [hy] at h₁
  nlinarith only [h₀, h₁]

end TuranUniversality.StructuralThree.PhysicalPolarization
