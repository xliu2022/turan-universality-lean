module

public import TuranUniversality.Hypergraph.Lagrangian
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

/-! # Zero pairs at an interior quadratic maximum

The quadratic form may have an arbitrary linear part. At a maximum on a
fixed-mass simplex, two positive coordinates with zero mutual and diagonal
quadratic coefficients have identical quadratic rows and linear terms.
The proof uses actual feasible transfers of mass and first variations.
-/

namespace TuranUniversality.StructuralThree.QuadraticZeroPairs

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def score (L : (ι → ℝ) →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (x : ι → ℝ) : ℝ := L x + B x x

def direction (a b : ι) : ι → ℝ := Pi.single a 1 - Pi.single b 1

def transfer (x : ι → ℝ) (a b : ι) (t : ℝ) : ι → ℝ := x + t • direction a b

theorem transfer_sum (x : ι → ℝ) (a b : ι) (t : ℝ) :
    ∑ i, transfer x a b t i = ∑ i,x i := by
  simp [transfer,direction,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,Pi.single_apply]

omit [Fintype ι] in
theorem transfer_nonneg (x : ι → ℝ) (hx : ∀ i,0 ≤ x i) (a b : ι) (hab : a ≠ b)
    (t : ℝ) (ha : -x a ≤ t) (hb : t ≤ x b) : ∀ i,0 ≤ transfer x a b t i := by
  intro i
  by_cases hia : i = a
  · subst i
    simp only [transfer,direction,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne hab,smul_eq_mul,sub_zero,mul_one]
    linarith
  · by_cases hib : i = b
    · subst i
      simp only [transfer,direction,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.single_eq_same,
        Pi.single_eq_of_ne hab.symm,smul_eq_mul,zero_sub,mul_neg,mul_one]
      linarith
    · simpa [transfer,direction,Pi.single_apply,hia,hib] using hx i

omit [Fintype ι] [DecidableEq ι] in
theorem expansion (L : (ι → ℝ) →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (hsym : ∀ x y,B x y = B y x) (x d : ι → ℝ) (t : ℝ) :
    score L B (x + t • d) = score L B x + t * (L d + 2 * B x d) + t^2 * B d d := by
  simp only [score,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hsym d x]
  ring

private theorem coefficient_nonpos (D Q r : ℝ) (hr : 0 < r)
    (h : ∀ t,0 ≤ t → t ≤ r → t*D+t^2*Q ≤ 0) : D ≤ 0 := by
  by_contra hn
  have hD : 0 < D := lt_of_not_ge hn
  let t := min r (D/(2*(|Q|+1)))
  have hden : 0 < 2*(|Q|+1) := by positivity
  have ht : 0 < t := lt_min hr (div_pos hD hden)
  have htr : t ≤ r := min_le_left _ _
  have htd : t*(2*(|Q|+1)) ≤ D := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hQ := mul_le_mul_of_nonneg_right (neg_abs_le Q) ht.le
  have hsum : 0 < D+Q*t := by nlinarith
  have hm := h t ht.le htr
  nlinarith [mul_pos ht hsum]

private theorem coefficient_zero (D Q r : ℝ) (hr : 0 < r)
    (h : ∀ t,-r ≤ t → t ≤ r → t*D+t^2*Q ≤ 0) : D = 0 := by
  have hle := coefficient_nonpos D Q r hr (fun t ht htr => h t (by linarith) htr)
  have hge := coefficient_nonpos (-D) Q r hr (by
    intro t ht htr
    have hn := h (-t) (by linarith) (by linarith)
    nlinarith)
  linarith

theorem stationary (L : (ι → ℝ) →ₗ[ℝ] ℝ) (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (hsym : ∀ x y,B x y = B y x) (x : ι → ℝ) (hx : ∀ i,0 ≤ x i)
    (hmax : ∀ y, (∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i → score L B y ≤ score L B x)
    (a b : ι) (hab : a ≠ b) (ha : 0 < x a) (hb : 0 < x b) :
    L (direction a b) + 2 * B x (direction a b) = 0 := by
  apply coefficient_zero _ (B (direction a b) (direction a b)) (min (x a) (x b)) (lt_min ha hb)
  intro t ht₁ ht₂
  have ht₁' : -x a ≤ t := by linarith [min_le_left (x a) (x b)]
  have ht₂' : t ≤ x b := ht₂.trans (min_le_right _ _)
  have h := hmax (transfer x a b t)
    (transfer_nonneg x hx a b hab t ht₁' ht₂') (transfer_sum x a b t)
  rw [transfer,expansion L B hsym] at h
  linarith

theorem zero_pair_twins (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (B : LinearMap.BilinForm ℝ (ι → ℝ)) (hsym : ∀ x y,B x y = B y x)
    (x : ι → ℝ) (hx : ∀ i,0 < x i)
    (hmax : ∀ y,(∀ i,0 ≤ y i) → (∑ i,y i) = ∑ i,x i → score L B y ≤ score L B x)
    (a b : ι)
    (haa : B (Pi.single a 1) (Pi.single a 1) = 0)
    (hbb : B (Pi.single b 1) (Pi.single b 1) = 0)
    (hab0 : B (Pi.single a 1) (Pi.single b 1) = 0) :
    (∀ c,B (Pi.single a 1) (Pi.single c 1) = B (Pi.single b 1) (Pi.single c 1)) ∧
      L (Pi.single a 1) = L (Pi.single b 1) := by
  by_cases hab : a = b
  · subst b
    exact ⟨fun _ => rfl,rfl⟩
  have hba0 : B (Pi.single b 1) (Pi.single a 1) = 0 := (hsym _ _).trans hab0
  let d := direction a b
  let t := x b / 2
  let y := transfer x a b t
  have ht : 0 < t := half_pos (hx b)
  have hd : L d + 2 * B x d = 0 := stationary L B hsym x (fun i => (hx i).le)
    hmax a b hab (hx a) (hx b)
  have hdd : B d d = 0 := by
    simp [d,direction,map_sub,LinearMap.sub_apply,haa,hbb,hab0,hba0]
  have hypos (i : ι) : 0 < y i := by
    by_cases hia : i = a
    · subst i
      simpa [y,transfer,direction,Pi.single_apply,hab,Ne.symm hab] using add_pos (hx a) ht
    · by_cases hib : i = b
      · subst i
        have hhalf : 0 < x b-t := by dsimp [t]; linarith [hx b]
        simpa [y,transfer,direction,Pi.single_apply,hab,Ne.symm hab,sub_eq_add_neg] using hhalf
      · simpa [y,transfer,direction,Pi.single_apply,hia,hib] using hx i
  have hysum : (∑ i,y i) = ∑ i,x i := transfer_sum x a b t
  have hyscore : score L B y = score L B x := by
    change score L B (x+t • d) = _
    rw [expansion L B hsym,hd,hdd]
    ring
  have hymax : ∀ z,(∀ i,0 ≤ z i) → (∑ i,z i) = ∑ i,y i → score L B z ≤ score L B y := by
    intro z hz hsum
    rw [hyscore]
    exact hmax z hz (hsum.trans hysum)
  have hrows (c : ι) : B (Pi.single a 1) (Pi.single c 1) = B (Pi.single b 1) (Pi.single c 1) := by
    by_cases hca : c = a
    · subst c
      exact haa.trans hba0.symm
    have hsx := stationary L B hsym x (fun i => (hx i).le) hmax c a hca (hx c) (hx a)
    have hsy := stationary L B hsym y (fun i => (hypos i).le) hymax c a hca (hypos c) (hypos a)
    have he : B y (direction c a) = B x (direction c a) +
        t*(B (Pi.single a 1) (Pi.single c 1)-B (Pi.single b 1) (Pi.single c 1)) := by
      simp [y,transfer,direction,map_add,map_sub,map_smul,LinearMap.add_apply,
        LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,haa,hba0]
      ring
    rw [he] at hsy
    have hprod : t*(B (Pi.single a 1) (Pi.single c 1)-B (Pi.single b 1) (Pi.single c 1)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht))
  refine ⟨hrows,?_⟩
  have hdx : B d x = 0 := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    apply Finset.sum_eq_zero
    intro i _
    have hi : B d (Pi.single i 1) = 0 := by
      simp [d,direction,map_sub,LinearMap.sub_apply,hrows i]
    have he : (fun j : ι => if i=j then (1:ℝ) else 0) = Pi.single i 1 := by
      funext j
      by_cases hij : i=j
      · subst j
        simp
      · simp [hij,Ne.symm hij]
    rw [he,hi,smul_zero]
  rw [hsym x d,hdx,mul_zero,add_zero] at hd
  exact sub_eq_zero.mp (by simpa only [d,direction,map_sub] using hd)

end TuranUniversality.StructuralThree.QuadraticZeroPairs
