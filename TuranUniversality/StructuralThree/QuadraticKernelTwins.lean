module

public import TuranUniversality.StructuralThree.QuadraticZeroPairs

@[expose] public section

/-! # Matrix version of the exact zero-pair twin theorem -/

namespace TuranUniversality.StructuralThree.QuadraticKernelTwins

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def linear (l : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ l

noncomputable def bilinear (K : ι → ι → ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  (1/2:ℝ) • Matrix.toBilin' K

noncomputable def objective (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  c + QuadraticZeroPairs.score (linear l) (bilinear K) x

theorem objective_formula (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ) (x : ι → ℝ) :
    objective c l K x = c + (∑ i,l i*x i) + (1/2:ℝ)*(∑ i,∑ j,x i*K i j*x j) := by
  simp [objective,QuadraticZeroPairs.score,linear,bilinear,dotProductBilin,dotProduct,
    Matrix.toBilin'_apply,add_assoc]

theorem linear_single (l : ι → ℝ) (a : ι) : linear l (Pi.single a 1) = l a := by
  simp [linear,dotProductBilin]

theorem bilinear_single (K : ι → ι → ℝ) (a b : ι) :
    bilinear K (Pi.single a 1) (Pi.single b 1) = (1/2:ℝ)*K a b := by
  simp [bilinear]

theorem zero_pair_twins (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ)
    (hsym : ∀ a b,K a b=K b a) (x : ι → ℝ) (hx : ∀ i,0 < x i)
    (hmax : ∀ y,(∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i →
      objective c l K y ≤ objective c l K x)
    (a b : ι) (haa : K a a=0) (hbb : K b b=0) (hab : K a b=0) :
    (∀ j,K a j=K b j) ∧ l a=l b := by
  have hK : (Matrix.toBilin' K).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (Matrix.IsSymm.ext (fun i j => hsym j i))
  have hB : ∀ x y,bilinear K x y=bilinear K y x := by
    intro x y
    simp only [bilinear,LinearMap.smul_apply,smul_eq_mul]
    rw [hK.eq]
  have hm : ∀ y,(∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i →
      QuadraticZeroPairs.score (linear l) (bilinear K) y ≤
        QuadraticZeroPairs.score (linear l) (bilinear K) x := by
    intro y hy hsum
    have h := hmax y hy hsum
    change c+_ ≤ c+_ at h
    linarith
  obtain ⟨hr,hL⟩ := QuadraticZeroPairs.zero_pair_twins (linear l) (bilinear K) hB x hx hm a b
    (by simp [bilinear_single,haa]) (by simp [bilinear_single,hbb]) (by simp [bilinear_single,hab])
  refine ⟨?_,by simpa only [linear_single] using hL⟩
  intro j
  have h := hr j
  simp only [bilinear_single] at h
  linarith

end TuranUniversality.StructuralThree.QuadraticKernelTwins
