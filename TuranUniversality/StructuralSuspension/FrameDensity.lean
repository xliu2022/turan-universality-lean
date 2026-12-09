module

public import TuranUniversality.StructuralSuspension.FixedRootFrameBound
public import TuranUniversality.Density.CliqueBound

@[expose] public section

/-! # Quantitative density of finite suspension frames

A clique homomorphism indicator is at least the number of preserved test
edges minus one less than the total number of test edges. Averaging over
actual independent vertex samples gives the clique union bound for real
probability weights. In particular, a three-graph of weighted edge density
above `3 / 4` has positive tetrahedron homomorphism density.

Combining this with the fixed-root contribution gives an explicit positive
lower bound for the actual balanced suspension frame. All statements use
finite graph homomorphism densities rather than a stipulated profile value.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension

open Density RGraph

variable {V : Type*} [DecidableEq V]

private theorem clique_homIndicator_lower
    (J : RGraph V 3) (k : ℕ) (f : Fin k → V) :
    (∑ e ∈ (clique (Fin k) 3).edges, truth (e.image f ∈ J.edges)) -
      ((k.choose 3 : ℝ) - 1) ≤ (clique (Fin k) 3).homIndicator J f := by
  classical
  let E := (clique (Fin k) 3).edges
  have hcard : E.card = k.choose 3 := by simp [E, clique]
  have hsum : (∑ e ∈ E, truth (e.image f ∈ J.edges)) =
      ((E.filter (fun e => e.image f ∈ J.edges)).card : ℝ) := by
    calc
      (∑ e ∈ E, truth (e.image f ∈ J.edges)) =
          ∑ _e ∈ E.filter (fun e => e.image f ∈ J.edges), (1 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e.image f ∈ J.edges <;> simp [truth, he]
      _ = _ := by simp
  change (∑ e ∈ E, truth (e.image f ∈ J.edges)) -
    ((k.choose 3 : ℝ) - 1) ≤ (clique (Fin k) 3).homIndicator J f
  by_cases hf : (clique (Fin k) 3).IsHom J f
  · have hfilter : E.filter (fun e => e.image f ∈ J.edges) = E :=
      Finset.filter_eq_self.mpr (fun e he => hf e he)
    rw [hsum, hfilter, hcard, homIndicator_of_hom _ _ hf]
    linarith
  · obtain ⟨e, he, hbad⟩ : ∃ e ∈ E, e.image f ∉ J.edges := by
      simpa only [IsHom, not_forall, exists_prop, E] using hf
    have hproper : E.filter (fun d => d.image f ∈ J.edges) ⊂ E := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hin : e ∈ E.filter (fun d => d.image f ∈ J.edges) := heq.symm ▸ he
      exact hbad (Finset.mem_filter.mp hin).2
    have hc := Finset.card_lt_card hproper
    rw [hcard] at hc
    have hc' : ((E.filter (fun d => d.image f ∈ J.edges)).card : ℝ) + 1 ≤
        (k.choose 3 : ℝ) := by exact_mod_cast hc
    rw [hsum, homIndicator_of_not_hom _ _ hf]
    linarith

/-- The union bound for an actual independently sampled complete three-graph.
No lower bound on `k` is needed; the edgeless cases also satisfy the formula. -/
theorem weightedHomDensity_clique_lower [Fintype V]
    (J : RGraph V 3) (a : V → ℝ) (ha : ProbabilityWeights a) (k : ℕ) :
    (k.choose 3 : ℝ) * (6 * J.edgePolynomial a) - ((k.choose 3 : ℝ) - 1) ≤
      (clique (Fin k) 3).weightedHomDensity J a := by
  have hmean := weightedMean_mono a ha.1 (clique_homIndicator_lower J k)
  have hsub : weightedMean a (fun f : Fin k → V =>
      (∑ e ∈ (clique (Fin k) 3).edges, truth (e.image f ∈ J.edges)) -
        ((k.choose 3 : ℝ) - 1)) =
      weightedMean a (fun f : Fin k → V =>
        ∑ e ∈ (clique (Fin k) 3).edges, truth (e.image f ∈ J.edges)) -
        weightedMean a (fun _ : Fin k → V => (k.choose 3 : ℝ) - 1) := by
    simp only [weightedMean, mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ e ∈ (clique (Fin k) 3).edges,
      weightedMean a (fun f : Fin k → V => truth (e.image f ∈ J.edges))) =
      (k.choose 3 : ℝ) * (6 * J.edgePolynomial a) := by
    calc
      _ = ∑ _e ∈ (clique (Fin k) 3).edges, 6 * J.edgePolynomial a := by
        apply Finset.sum_congr rfl
        intro e he
        exact J.weightedMean_image_edge a ha.2 k e ((clique (Fin k) 3).uniform e he)
      _ = _ := by simp [clique]
  rw [hsub, weightedMean_sum, weightedMean_const a ha.2, hsum] at hmean
  exact hmean

/-- The actual tetrahedron homomorphism density is at least four times
the weighted edge density minus three. -/
theorem weightedHomDensity_tetrahedron_lower [Fintype V]
    (J : RGraph V 3) (a : V → ℝ) (ha : ProbabilityWeights a) :
    4 * (6 * J.edgePolynomial a) - 3 ≤
      (clique (Fin 4) 3).weightedHomDensity J a := by
  convert weightedHomDensity_clique_lower J a ha 4 using 1
  norm_num

/-- A concrete lower bound for the balanced suspension frame, depending
only on the suspension size and an inner edge-density lower bound. -/
noncomputable def balancedFrameLower (s : ℕ) (μ₀ : ℝ) : ℝ :=
  ((s + 3 : ℝ)⁻¹) ^ s * (3 / (s + 3 : ℝ)) ^ 4 * (4 * μ₀ - 3)

theorem balancedFrameLower_pos (s : ℕ) (μ₀ : ℝ) (hμ₀ : (3 : ℝ) / 4 < μ₀) :
    0 < balancedFrameLower s μ₀ := by
  have hinner : 0 < 4 * μ₀ - 3 := by linarith
  unfold balancedFrameLower
  positivity

theorem weightedHomDensity_balanced_frame_lower [Fintype V]
    (s : ℕ) (J : RGraph V 3) (a : V → ℝ) (ha : ProbabilityWeights a)
    (μ₀ : ℝ) (hμ : μ₀ ≤ 6 * J.edgePolynomial a) :
    balancedFrameLower s μ₀ ≤
      ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s a) := by
  have hinner : 4 * μ₀ - 3 ≤ (clique (Fin 4) 3).weightedHomDensity J a := by
    have h := weightedHomDensity_tetrahedron_lower J a ha
    linarith
  have hcoef : 0 ≤ ((s + 3 : ℝ)⁻¹) ^ s * (3 / (s + 3 : ℝ)) ^ 4 := by positivity
  exact (mul_le_mul_of_nonneg_left hinner hcoef).trans
    (weightedHomDensity_tetrahedron_balanced_lower s J a ha.1)

/-- The positive constant and its actual frame-density bound are available
together for subsequent finite sampling arguments. -/
theorem balancedFrameLower_pos_and_le [Fintype V]
    (s : ℕ) (J : RGraph V 3) (a : V → ℝ) (ha : ProbabilityWeights a)
    (μ₀ : ℝ) (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ 6 * J.edgePolynomial a) :
    0 < balancedFrameLower s μ₀ ∧
      balancedFrameLower s μ₀ ≤
        ((clique (Fin 4) 3).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s a) :=
  ⟨balancedFrameLower_pos s μ₀ hμ₀,
    weightedHomDensity_balanced_frame_lower s J a ha μ₀ hμ⟩

end TuranUniversality.StructuralSuspension
