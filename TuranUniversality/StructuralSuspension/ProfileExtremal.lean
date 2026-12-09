module

public import TuranUniversality.StructuralSuspension.SuspensionProfiles
public import TuranUniversality.StructuralSuspension.DensityScaling
public import TuranUniversality.StructuralSuspension.NearExtremalEdit
public import TuranUniversality.Structural.ExtremalProfileSequences

@[expose] public section

/-! # Exact image of the ordinary extremal space under balanced suspension

Forward images are limits of actual homomorphism-free suspended templates.
For exhaustion, ordinary near-extremizers are completed on their original
carriers, and compactness extracts an extremal limit of their actual data
projections. The proved finite coordinate coupling identifies the original
outer limit with its balanced suspension.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension.SuspensionProfiles

open Partition

theorem weightedProfile_mem_free
    {V : Type*} [DecidableEq V] [Fintype V]
    (F : Finset (FiniteGraph 3)) (J : RGraph V 3)
    (hJ : familyHomFree F J) (x : V → ℝ) (hx : ProbabilityWeights x) :
    SetFamily.weightedProfile J x ∈ SetFamily.freeLimitProfiles (F : Set _) := by
  refine ⟨SetFamily.isLimitProfile_weighted J x hx, ?_⟩
  intro A hA
  exact A.2.weightedHomDensity_eq_zero_of_homFree J (hJ A hA) x

/-- Every inner ordinary extremal profile has an ordinary output-free
extremal suspension. This inclusion does not require the `3/4` bound. -/
theorem profileMap_mem_extremal (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ)
    (W : SetFamily.Profile 3) (hW : W ∈ SetFamily.extremalProfiles F) :
    profileMap s W ∈ SetFamily.extremalProfiles (outputFamily F s) := by
  obtain ⟨G, hpos, hG, _, hprof, hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence F W hW
  let x n (_ : Fin (G n).1) : ℝ := ((G n).1 : ℝ)⁻¹
  have hx n : ProbabilityWeights (x n) := by
    have hp : (0 : ℝ) < (G n).1 := by exact_mod_cast hpos n
    exact ⟨fun _ => inv_nonneg.mpr hp.le, by simp [x, hp.ne']⟩
  have hweighted : Tendsto (fun n => SetFamily.weightedProfile (G n).2 (x n))
      atTop (𝓝 W) := by
    simpa only [x, SetFamily.weightedProfile_uniform] using hprof
  have houter : Tendsto (fun n => SetFamily.weightedProfile ((G n).2.suspension s)
      (RGraph.suspensionWeights s (x n))) atTop (𝓝 (profileMap s W)) := by
    have hm := (continuous_profileMap s).tendsto W |>.comp hweighted
    exact hm.congr' (Eventually.of_forall (fun n =>
      profileMap_weightedProfile s (G n).2 (x n) (hx n)))
  have hfree n : familyHomFree (outputFamily F s) ((G n).2.suspension s) :=
    (Canonical.suspension F hedges (G n).2 (hG n) s).familyHomFree (outputCutoff F s)
  have hlimitfree : profileMap s W ∈
      SetFamily.freeLimitProfiles (outputFamily F s : Set _) := by
    apply (SetFamily.isCompact_freeLimitProfiles _).isClosed.mem_of_tendsto houter
    apply Eventually.of_forall
    intro n
    refine ⟨SetFamily.isLimitProfile_weighted _ _
      (RGraph.suspensionWeights_probability s (x n) (hx n)), ?_⟩
    intro A hA
    exact A.2.weightedHomDensity_eq_zero_of_homFree _ (hfree n A hA) _
  have hinner : Tendsto (fun n => 6 * (G n).2.edgePolynomial (x n))
      atTop (𝓝 (familyTuranDensity F)) := by
    simpa only [RGraph.oneEdge_homDensity_polynomial, Fintype.card_fin,
      show (Nat.factorial 3 : ℝ) = 6 by norm_num] using hedge
  have hpoly : Tendsto (fun n => (G n).2.edgePolynomial (x n))
      atTop (𝓝 (familyTuranDensity F / 6)) := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)] using
      hinner.div_const (6 : ℝ)
  have hpout : Tendsto (fun n => ((G n).2.suspension s).edgePolynomial
      (RGraph.suspensionWeights s (x n))) atTop (𝓝 (optimum F s)) := by
    simpa only [RGraph.suspensionWeights_value, optimum, MassConvergence.cap] using
      hpoly.const_mul (MassConvergence.cap s)
  have heout : Tendsto (fun n => SetFamily.weightedProfile ((G n).2.suspension s)
      (RGraph.suspensionWeights s (x n)) (SetFamily.edgeTest (s + 3))) atTop
      (𝓝 (familyTuranDensity (outputFamily F s))) := by
    rw [outputFamily_density_eq F hedges s]
    change Tendsto (fun n => (RGraph.oneEdge (s + 3)).weightedHomDensity
      ((G n).2.suspension s) (RGraph.suspensionWeights s (x n))) atTop
      (𝓝 (((s + 3).factorial : ℝ) * optimum F s))
    simp_rw [RGraph.weightedHomDensity_oneEdge]
    exact hpout.const_mul ((s + 3).factorial : ℝ)
  exact ⟨hlimitfree, tendsto_nhds_unique ((tendsto_pi_nhds.mp houter) _) heout⟩

/-- Every outer ordinary extremal profile is the suspension of an inner
ordinary extremal profile. No assumption about a canonical approximating
sequence is imposed on the input outer profile. -/
theorem exists_inner_extremal (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (W : SetFamily.Profile (s + 3))
    (hW : W ∈ SetFamily.extremalProfiles (outputFamily F s)) :
    ∃ U : SetFamily.Profile 3, U ∈ SetFamily.extremalProfiles F ∧ W = profileMap s U := by
  classical
  obtain ⟨G, hpos, hG, hsize, hprof, hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence (outputFamily F s) W hW
  have hfac : ((s + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hval : Tendsto (fun n => ((G n).2.edges.card : ℝ) /
      (Fintype.card (Fin (G n).1) : ℝ) ^ (s + 3)) atTop (𝓝 (optimum F s)) := by
    have h := hedge.div_const ((s + 3).factorial : ℝ)
    rw [outputFamily_density_eq F hedges s, mul_div_cancel_left₀ _ hfac] at h
    convert h using 1
    funext n
    rw [RGraph.oneEdge_homDensity, div_right_comm, mul_div_cancel_left₀ _ hfac]
  obtain ⟨H, θ, _, _, hfree, _, _, _, hinner, hprob, hcoord⟩ :=
    near_extremal_suspended_product F s hedges hμ₀ hμ (fun n => (G n).2)
      (fun n => familyHomFree_free _ _ (hG n))
      (by simpa only [Fintype.card_fin] using hpos) atTop
      (by simpa only [Fintype.card_fin] using hsize) hval
  let x n (_ : Fin (G n).1) : ℝ := (Fintype.card (Fin (G n).1) : ℝ)⁻¹
  let a n := normalizedDataWeight (θ n) (x n)
  let J n := projected (H n) (θ n)
  let Q n := SetFamily.weightedProfile (J n) (a n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hprob
  have hprobN n : ProbabilityWeights (a (n + N)) := hN _ (Nat.le_add_left N n)
  have hmem n : Q (n + N) ∈ SetFamily.freeLimitProfiles (F : Set _) :=
    weightedProfile_mem_free F (J (n + N)) (hfree (n + N)) _ (hprobN n)
  obtain ⟨U, hU, φ, hφ, hUlim⟩ := (SetFamily.isCompact_freeLimitProfiles (F : Set _)).tendsto_subseq
    (x := fun n => Q (n + N)) hmem
  let σ n := φ n + N
  have hσ : Tendsto σ atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hUlim' : Tendsto (fun n => Q (σ n)) atTop (𝓝 U) := hUlim
  have hUedge : U (SetFamily.edgeTest 3) = familyTuranDensity F := by
    have hi : Tendsto (fun n => Q (σ n) (SetFamily.edgeTest 3)) atTop
        (𝓝 (familyTuranDensity F)) := by
      have h := (hinner.comp hσ).const_mul (6 : ℝ)
      simpa only [Q, J, a, x, Function.comp_apply, SetFamily.weightedProfile, SetFamily.edgeTest,
        RGraph.weightedHomDensity_oneEdge, show (Nat.factorial 3 : ℝ) = 6 by norm_num,
        mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0)] using h
    exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hUlim') _) hi
  refine ⟨U, ⟨hU, hUedge⟩, ?_⟩
  have hm := (continuous_profileMap s).tendsto U |>.comp hUlim'
  have hw : Tendsto (fun n => profileMap s (Q (σ n))) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro A
    have h := ((tendsto_pi_nhds.mp hprof) A).comp hσ
    have hd := (hcoord A).comp hσ
    have hc := h.sub hd
    apply (show Tendsto (fun n => A.2.weightedHomDensity ((J (σ n)).suspension s)
        (RGraph.suspensionWeights s (a (σ n)))) atTop (𝓝 (W A)) from by
      simpa only [SetFamily.profile, Function.comp_apply, J, a, x,
        sub_sub_cancel, sub_zero] using hc).congr'
    apply Eventually.of_forall
    intro n
    exact (congrFun (profileMap_weightedProfile s (J (σ n)) (a (σ n))
      (hprobN (φ n))) A).symm
  exact tendsto_nhds_unique hw hm

theorem extremalProfiles_eq_image (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    SetFamily.extremalProfiles (outputFamily F s) =
      profileMap s '' SetFamily.extremalProfiles F := by
  apply Set.Subset.antisymm
  · intro W hW
    obtain ⟨U, hU, rfl⟩ := exists_inner_extremal F s hedges hμ₀ hμ W hW
    exact ⟨U, hU, rfl⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact profileMap_mem_extremal F hedges s U hU

end TuranUniversality.StructuralSuspension.SuspensionProfiles
