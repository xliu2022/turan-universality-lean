module

public import TuranUniversality.StructuralThree.RootedCanonicalPresentation
public import TuranUniversality.StructuralThree.GuardedFiberWeights
public import TuranUniversality.StructuralThree.WeightedRestrictedCollisions
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Original data vertices retain their individual uniform weights

The canonical ordinary-to-rooted map collapses root classes only. Every
data vertex has weight exactly `1 / n`, so every subset of data vertices
has square mass at most `1 / n`, independently of subsequent role choices.
-/

namespace TuranUniversality.StructuralThree.CanonicalDataWeights

open Density RootedCanonicalPresentation Filter
open scoped BigOperators Classical Topology

set_option backward.isDefEq.respectTransparency false

variable {Roots V : Type*} [Fintype Roots] [DecidableEq Roots]
  [Fintype V] [DecidableEq V]

omit [Fintype Roots] in
theorem data_weight (θ : V → Option Roots) (x : V → ℝ) (d : Data θ) :
    pushforwardWeight (collapse θ) x (Sum.inr d) = x d.val := by
  rw [GuardedFiberWeights.fiber_sum_ite]
  simp only [collapse_eq_data_iff]
  simp

omit [Fintype Roots] in
theorem uniform_data_weight (θ : V → Option Roots) (d : Data θ) :
    pushforwardWeight (collapse θ) (fun _ : V => (Fintype.card V : ℝ)⁻¹) (Sum.inr d) =
      (Fintype.card V : ℝ)⁻¹ := data_weight θ _ d

theorem squareMass_le (θ : V → Option Roots) (S : Finset (Roots ⊕ Data θ))
    (hS : ∀ r,Sum.inl r ∉ S) (hn : 0 < Fintype.card V) :
    WeightedRestrictedCollisions.squareMass S
      (pushforwardWeight (collapse θ) (fun _ : V => (Fintype.card V : ℝ)⁻¹)) ≤
        (Fintype.card V : ℝ)⁻¹ := by
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let y := pushforwardWeight (collapse θ) (fun _ : V => (Fintype.card V : ℝ)⁻¹)
  have hy : ProbabilityWeights y := pushforwardWeight_probability _ _ probabilityWeights_uniform
  have he (v : Roots ⊕ Data θ) (hv : v ∈ S) : y v = (Fintype.card V : ℝ)⁻¹ := by
    cases v with
    | inl r => exact (hS r hv).elim
    | inr d => exact uniform_data_weight θ d
  have hs : (∑ v ∈ S,y v) ≤ 1 := by
    calc
      _ ≤ ∑ v,y v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun v _ _ => hy.1 v)
      _ = 1 := hy.2
  change (∑ v ∈ S,(y v)^2) ≤ _
  calc
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ v ∈ S,y v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      rw [he v hv]
      ring
    _ ≤ (Fintype.card V : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := mul_one _

theorem squareMass_tendsto_zero {Index : Type*} {W : Index → Type*}
    [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (θ : ∀ i,W i → Option Roots) (S : ∀ i,Finset (Roots ⊕ Data (θ i)))
    (hS : ∀ i r,Sum.inl r ∉ S i) (hn : ∀ i,0 < Fintype.card (W i))
    (l : Filter Index) (hsize : Tendsto (fun i => Fintype.card (W i)) l atTop) :
    Tendsto (fun i => WeightedRestrictedCollisions.squareMass (S i)
      (pushforwardWeight (collapse (θ i)) (fun _ : W i => (Fintype.card (W i) : ℝ)⁻¹)))
      l (𝓝 0) := by
  have hi : Tendsto (fun i => (Fintype.card (W i) : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun i => WeightedRestrictedCollisions.squareMass_nonneg _ _)
    (fun i => squareMass_le (θ i) (S i) (hS i) (hn i))

end TuranUniversality.StructuralThree.CanonicalDataWeights
