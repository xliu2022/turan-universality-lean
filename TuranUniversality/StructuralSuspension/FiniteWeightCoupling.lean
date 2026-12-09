module

public import TuranUniversality.Uniformity.MassOptimization
public import TuranUniversality.Density.WeightedHomWeightDistance
public import TuranUniversality.Density.WeightedHomPushforward
public import TuranUniversality.Density.WeightedHomConvergence

@[expose] public section

/-! # Finite suspension coordinates with unbalanced masses

The inner three-graph and its probability weighting remain actual finite
objects. Root masses and total data mass determine a probability weighting
on its suspension. The L1 distance from the existing balanced weighting is
exactly the sum of the root-mass and data-mass deviations.

Every homomorphism coordinate therefore has a bound independent of the
host size. An inverse-image completion adds only the existing weighted
edge-deficit term. No limit-profile map or canonical classification is
assumed, and test graphs may have isolated vertices.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension

open Density RGraph Filter Topology

/-- Root masses `y` and total data mass `t`, with normalized data weights `a`. -/
noncomputable def massWeights {V : Type*} (s : ℕ) (y : Fin s → ℝ)
    (t : ℝ) (a : V → ℝ) : Fin s ⊕ V → ℝ :=
  Sum.elim y (fun v => t * a v)

variable {U V W : Type*}

theorem massWeights_probability [Fintype V]
    (s : ℕ) (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (ha : ProbabilityWeights a) (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t)
    (hmass : t + ∑ i, y i = 1) :
    ProbabilityWeights (massWeights s y t a) := by
  refine ⟨?_, ?_⟩
  · intro v
    cases v with
    | inl i => exact hy i
    | inr v => exact mul_nonneg ht (ha.1 v)
  · simp only [massWeights, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      ← Finset.mul_sum, ha.2, mul_one]
    linarith

/-- The exact distance formula only needs the normalized data weighting;
the other masses may even be signed. -/
theorem massWeights_l1_balanced [Fintype V]
    (s : ℕ) (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (ha : ProbabilityWeights a) :
    (∑ v : Fin s ⊕ V,
      |massWeights s y t a v - suspensionWeights s a v|) =
      (∑ i, |y i - (s + 3 : ℝ)⁻¹|) + |t - 3 / (s + 3 : ℝ)| := by
  simp only [Fintype.sum_sum_type, massWeights, suspensionWeights,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  calc
    (∑ v, |t * a v - (3 / (s + 3 : ℝ)) * a v|) =
        ∑ v, |t - 3 / (s + 3 : ℝ)| * a v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← sub_mul, abs_mul, abs_of_nonneg (ha.1 v)]
    _ = |t - 3 / (s + 3 : ℝ)| := by
      rw [← Finset.mul_sum, ha.2, mul_one]

/-- Every finite test coordinate is controlled by the exact mass deviation. -/
theorem weightedHomDensity_massWeights_abs_sub_le
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (A : RGraph U (s + 3)) (J : RGraph V 3)
    (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (ha : ProbabilityWeights a) (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t)
    (hmass : t + ∑ i, y i = 1) :
    |A.weightedHomDensity (J.suspension s) (massWeights s y t a) -
      A.weightedHomDensity (J.suspension s) (suspensionWeights s a)| ≤
      (Fintype.card U : ℝ) *
        ((∑ i, |y i - (s + 3 : ℝ)⁻¹|) + |t - 3 / (s + 3 : ℝ)|) := by
  have h := A.weightedHomDensity_weights_abs_sub_le (J.suspension s)
    (massWeights s y t a) (suspensionWeights s a)
    (massWeights_probability s y t a ha hy ht hmass)
    (suspensionWeights_probability s a ha)
  rwa [massWeights_l1_balanced s y t a ha] at h

/-- Collapsing root classes preserves all actual coordinates with the
corresponding fiber weights. This identity needs no positivity assumption. -/
theorem weightedHomDensity_inverseImage_massWeights
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (s : ℕ) (A : RGraph U (s + 3)) (J : RGraph V 3)
    (c : W → Fin s ⊕ V) (x : W → ℝ)
    (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (hpush : pushforwardWeight c x = massWeights s y t a) :
    A.weightedHomDensity ((J.suspension s).inverseImage c) x =
      A.weightedHomDensity (J.suspension s) (massWeights s y t a) := by
  rw [A.weightedHomDensity_inverseImage, hpush]

/-- A true finite inverse-image completion contributes only its weighted
edge deficit. The remaining term is the exact deviation from balanced masses. -/
theorem weightedHomDensity_completion_abs_sub_le
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (s : ℕ) (A : RGraph U (s + 3)) (J : RGraph V 3)
    (G H : RGraph W (s + 3)) (c : W → Fin s ⊕ V) (x : W → ℝ)
    (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (hx : ProbabilityWeights x) (ha : ProbabilityWeights a)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) (hmass : t + ∑ i, y i = 1)
    (hsub : G.edges ⊆ H.edges)
    (hH : H = (J.suspension s).inverseImage c)
    (hpush : pushforwardWeight c x = massWeights s y t a) :
    |A.weightedHomDensity G x -
      A.weightedHomDensity (J.suspension s) (suspensionWeights s a)| ≤
      (Fintype.card U : ℝ) *
        ((∑ i, |y i - (s + 3 : ℝ)⁻¹|) + |t - 3 / (s + 3 : ℝ)|) +
      ((s + 3).factorial : ℝ) * A.edges.card *
        (H.edgePolynomial x - G.edgePolynomial x) := by
  have hcompletion := A.weightedHomDensity_sub_bounds G H hsub x hx
  have hfirst : |A.weightedHomDensity G x - A.weightedHomDensity H x| ≤
      ((s + 3).factorial : ℝ) * A.edges.card *
        (H.edgePolynomial x - G.edgePolynomial x) := by
    rw [abs_sub_comm, abs_of_nonneg hcompletion.1]
    exact hcompletion.2
  have hsecond : |A.weightedHomDensity H x -
      A.weightedHomDensity (J.suspension s) (suspensionWeights s a)| ≤
      (Fintype.card U : ℝ) *
        ((∑ i, |y i - (s + 3 : ℝ)⁻¹|) + |t - 3 / (s + 3 : ℝ)|) := by
    rw [hH, weightedHomDensity_inverseImage_massWeights s A J c x y t a hpush]
    exact weightedHomDensity_massWeights_abs_sub_le s A J y t a ha hy ht hmass
  calc
    _ ≤ |A.weightedHomDensity G x - A.weightedHomDensity H x| +
        |A.weightedHomDensity H x -
          A.weightedHomDensity (J.suspension s) (suspensionWeights s a)| :=
      abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- Mass and completion errors tending to zero force every actual test
coordinate to agree asymptotically. Both finite carriers may vary. -/
theorem weightedHomDensity_completion_sub_tendsto_zero
    {I : Type*} {V W : I → Type*}
    [Fintype U] [DecidableEq U]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (s : ℕ) (A : RGraph U (s + 3)) (J : ∀ i, RGraph (V i) 3)
    (G H : ∀ i, RGraph (W i) (s + 3))
    (c : ∀ i, W i → Fin s ⊕ V i) (x : ∀ i, W i → ℝ)
    (y : I → Fin s → ℝ) (t : I → ℝ) (a : ∀ i, V i → ℝ)
    (hx : ∀ i, ProbabilityWeights (x i)) (ha : ∀ i, ProbabilityWeights (a i))
    (hy : ∀ i j, 0 ≤ y i j) (ht : ∀ i, 0 ≤ t i)
    (hmass : ∀ i, t i + ∑ j, y i j = 1)
    (hsub : ∀ i, (G i).edges ⊆ (H i).edges)
    (hH : ∀ i, H i = ((J i).suspension s).inverseImage (c i))
    (hpush : ∀ i, pushforwardWeight (c i) (x i) = massWeights s (y i) (t i) (a i))
    (l : Filter I)
    (hbalance : Tendsto (fun i =>
      (∑ j, |y i j - (s + 3 : ℝ)⁻¹|) + |t i - 3 / (s + 3 : ℝ)|) l (𝓝 0))
    (hedit : Tendsto (fun i =>
      (H i).edgePolynomial (x i) - (G i).edgePolynomial (x i)) l (𝓝 0)) :
    Tendsto (fun i => A.weightedHomDensity (G i) (x i) -
      A.weightedHomDensity ((J i).suspension s) (suspensionWeights s (a i))) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _)
    (fun i => weightedHomDensity_completion_abs_sub_le s A (J i) (G i) (H i)
      (c i) (x i) (y i) (t i) (a i) (hx i) (ha i) (hy i) (ht i) (hmass i)
      (hsub i) (hH i) (hpush i))
  simpa only [mul_zero, zero_add] using
    (hbalance.const_mul (Fintype.card U : ℝ)).add
      (hedit.const_mul (((s + 3).factorial : ℝ) * A.edges.card))

end TuranUniversality.StructuralSuspension
