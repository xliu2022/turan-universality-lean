module

public import TuranUniversality.StructuralThree.QuadraticKernelTwins
public import TuranUniversality.StructuralThree.RandomClonePolynomial

@[expose] public section

/-! # Pooling zero-neighbors detects nontransitive zero triples

Each operation changes only weights in the original quadratic model. The
weighted average preserves every coordinate, while its quadratic gain is
exactly the kernel weight inside zero-neighborhoods. This gives a bound
independent of the number or minimum mass of the original coordinates.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.QuadraticZeroPooling

open QuadraticKernelTwins
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def neighbors (K : ι → ι → ℝ) (b : ι) : Finset ι := Finset.univ.filter (fun a => K b a=0)

omit [DecidableEq ι] in
@[simp] theorem mem_neighbors (K : ι → ι → ℝ) (b a : ι) :
    a ∈ neighbors K b ↔ K b a=0 := by simp [neighbors]

def restricted (K : ι → ι → ℝ) (x : ι → ℝ) (b a : ι) : ℝ :=
  if K b a=0 then x a else 0

def pool (K : ι → ι → ℝ) (x : ι → ℝ) (b : ι) : ι → ℝ :=
  RandomClone.weights x (neighbors K b) b

theorem pool_nonneg (K : ι → ι → ℝ) (x : ι → ℝ) (hx : ∀ i,0 ≤ x i) (b : ι) :
    ∀ i,0 ≤ pool K x b i := RandomClone.weights_nonneg x _ b hx

theorem pool_sum (K : ι → ι → ℝ) (hdiag : ∀ i,K i i=0) (x : ι → ℝ) (b : ι) :
    ∑ i,pool K x b i = ∑ i,x i :=
  RandomClone.sum_weights x _ b ((mem_neighbors K b b).mpr (hdiag b))

theorem pool_formula (K : ι → ι → ℝ) (hdiag : ∀ i,K i i=0)
    (x : ι → ℝ) (b a : ι) :
    pool K x b a = (if b=a then RandomClone.mass x (neighbors K b) else 0) +
      (if K b a=0 then 0 else x a) := by
  by_cases hba : b=a
  · subst a
    simp [pool,RandomClone.weights,hdiag b]
  · simp [pool,RandomClone.weights,hba,Ne.symm hba]

theorem mean_coordinate (K : ι → ι → ℝ) (hsym : ∀ a b,K a b=K b a)
    (hdiag : ∀ i,K i i=0) (x : ι → ℝ) (a : ι) :
    ∑ b,x b*pool K x b a = (∑ b,x b)*x a := by
  simp_rw [pool_formula K hdiag, mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ b,x b*(if b=a then RandomClone.mass x (neighbors K b) else 0)) =
      x a * RandomClone.mass x (neighbors K a) := by simp
  rw [hfirst]
  have hsecond : (∑ b,x b*(if K b a=0 then 0 else x a)) =
      (∑ b,if K a b=0 then 0 else x b)*x a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [hsym b a]
    split_ifs <;> simp
  rw [hsecond]
  have hm : RandomClone.mass x (neighbors K a) + (∑ b,if K a b=0 then 0 else x b) = ∑ b,x b := by
    rw [RandomClone.mass,neighbors,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  nlinarith [congrArg (fun z : ℝ => z*x a) hm]

theorem mean_delta (K : ι → ι → ℝ) (hsym : ∀ a b,K a b=K b a)
    (hdiag : ∀ i,K i i=0) (x : ι → ℝ) :
    ∑ b,x b • (pool K x b - x) = (0 : ι → ℝ) := by
  funext a
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul,
    mul_sub,Finset.sum_sub_distrib]
  rw [mean_coordinate K hsym hdiag,← Finset.sum_mul,sub_self]

theorem delta_formula (K : ι → ι → ℝ) (hdiag : ∀ i,K i i=0)
    (x : ι → ℝ) (b : ι) :
    pool K x b-x = RandomClone.mass x (neighbors K b) • Pi.single b 1 - restricted K x b := by
  funext a
  rw [Pi.sub_apply,pool_formula K hdiag]
  by_cases hba : b=a
  · subst a
    simp [restricted,hdiag b]
  · simp [restricted,hba,Ne.symm hba]
    split_ifs <;> ring

theorem bilinear_restricted_zero (K : ι → ι → ℝ) (x : ι → ℝ) (b : ι) :
    bilinear K (Pi.single b 1) (restricted K x b) = 0 := by
  simp only [bilinear,LinearMap.smul_apply,smul_eq_mul,Matrix.toBilin'_apply]
  have h : (∑ i,∑ j,(Pi.single b (1:ℝ) : ι → ℝ) i*K i j*restricted K x b j) = 0 := by
    rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same,one_mul]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : K b j=0 <;> simp [restricted,hj]
    · intro i _ hib
      simp [Pi.single_eq_of_ne hib]
    · simp
  rw [h,mul_zero]

theorem delta_quadratic (K : ι → ι → ℝ) (hsym : ∀ a b,K a b=K b a)
    (hdiag : ∀ i,K i i=0) (x : ι → ℝ) (b : ι) :
    bilinear K (pool K x b-x) (pool K x b-x) =
      bilinear K (restricted K x b) (restricted K x b) := by
  have hBsym : (Matrix.toBilin' K).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (Matrix.IsSymm.ext (fun i j => hsym j i))
  have hleft := bilinear_restricted_zero K x b
  have hright : bilinear K (restricted K x b) (Pi.single b 1)=0 := by
    unfold bilinear at hleft ⊢
    simp only [LinearMap.smul_apply,smul_eq_mul] at hleft ⊢
    rwa [hBsym.eq]
  rw [delta_formula K hdiag]
  simp [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hleft,hright,bilinear_single,hdiag]

def badTripleWeight (K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ b,x b*bilinear K (restricted K x b) (restricted K x b)

theorem pooling_identity (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ)
    (hsym : ∀ a b,K a b=K b a) (hdiag : ∀ i,K i i=0) (x : ι → ℝ) :
    ∑ b,x b*objective c l K (pool K x b) =
      (∑ b,x b)*objective c l K x + badTripleWeight K x := by
  let δ := fun b => pool K x b-x
  have hB : (Matrix.toBilin' K).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr
    (Matrix.IsSymm.ext (fun i j => hsym j i))
  have hsymB : ∀ y z,bilinear K y z=bilinear K z y := by
    intro y z
    simp only [bilinear,LinearMap.smul_apply,smul_eq_mul]
    rw [hB.eq]
  have hmean : (∑ b,x b • δ b) = 0 := mean_delta K hsym hdiag x
  have hlin : (∑ b,x b*linear l (δ b)) = 0 := by
    have h := congrArg (linear l) hmean
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h
  have hbil : (∑ b,x b*bilinear K x (δ b)) = 0 := by
    have h := congrArg (bilinear K x) hmean
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h
  have hp (b : ι) : objective c l K (pool K x b) = objective c l K x +
      linear l (δ b)+2*bilinear K x (δ b)+bilinear K (restricted K x b) (restricted K x b) := by
    have he : pool K x b=x+(1:ℝ) • δ b := by
      ext i
      simp [δ]
    rw [objective,he,QuadraticZeroPairs.expansion (linear l) (bilinear K) hsymB]
    rw [show bilinear K (δ b) (δ b)=_ from delta_quadratic K hsym hdiag x b]
    dsimp only [objective]
    ring
  calc
    _ = ∑ b,(x b*objective c l K x + x b*linear l (δ b) +
        2*(x b*bilinear K x (δ b)) + x b*bilinear K (restricted K x b) (restricted K x b)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hp]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hlin,hbil,
        mul_zero,add_zero,badTripleWeight]

theorem badTripleWeight_le_deficit (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ)
    (hsym : ∀ a b,K a b=K b a) (hdiag : ∀ i,K i i=0) (x : ι → ℝ)
    (hx : ∀ i,0 ≤ x i) (F : ℝ)
    (hmax : ∀ y,(∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i → objective c l K y ≤ F) :
    badTripleWeight K x ≤ (∑ i,x i)*(F-objective c l K x) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hmax (pool K x b) (pool_nonneg K x hx b)
      (pool_sum K hdiag x b)) (hx b))
  rw [pooling_identity c l K hsym hdiag,← Finset.sum_mul] at h
  nlinarith

theorem badTripleWeight_nonneg (K : ι → ι → ℝ) (hK : ∀ i j,0 ≤ K i j)
    (x : ι → ℝ) (hx : ∀ i,0 ≤ x i) : 0 ≤ badTripleWeight K x := by
  have hr (b i : ι) : 0 ≤ restricted K x b i := by
    unfold restricted
    split_ifs
    · exact hx i
    · exact le_rfl
  unfold badTripleWeight
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (hx b)
  simp only [bilinear,LinearMap.smul_apply,smul_eq_mul,Matrix.toBilin'_apply]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hr b i) (hK i j)) (hr b j)

theorem badTripleWeight_le_probability_deficit (c : ℝ) (l : ι → ℝ) (K : ι → ι → ℝ)
    (hsym : ∀ a b,K a b=K b a) (hdiag : ∀ i,K i i=0) (x : ι → ℝ)
    (hx : ∀ i,0 ≤ x i) (hm : (∑ i,x i) ≤ 1) (F : ℝ)
    (hmax : ∀ y,(∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i → objective c l K y ≤ F) :
    badTripleWeight K x ≤ F-objective c l K x := by
  have h := badTripleWeight_le_deficit c l K hsym hdiag x hx F hmax
  have hg : 0 ≤ F-objective c l K x := sub_nonneg.mpr (hmax x hx rfl)
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hm hg])

end TuranUniversality.StructuralThree.QuadraticZeroPooling
