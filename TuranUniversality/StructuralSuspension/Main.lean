module

public import TuranUniversality.StructuralSuspension.DensityScaling
public import TuranUniversality.StructuralSuspension.OrdinaryStructure
public import TuranUniversality.StructuralSuspension.ProfileTopology
public import TuranUniversality.StructuralSuspension.FiniteProfileStability

@[expose] public section

/-! # The four conclusions of structural suspension

This is the consolidated V5 Theorem 9.1 interface. The output family is the
explicit finite enumeration `outputFamily F s`. Its construction uses neither
the exact Turán density nor the supplied lower bound. The specification uses
ordinary forbidden-subgraph avoidance, actual edits on the original vertex
set, the entire ordinary extremal spaces, and the existing public fixed
finite-profile stability predicate.

The theorem is proved for `s ≥ 0`; the paper's `r ≥ 4` is `r = s + 3` with
`s ≥ 1`. This file does not assert a coded primitive-recursive compiler or
construct the new three-uniform structural base family of V5 Theorem 1.3.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Partition Registry.Structural PartitionRounding SuspensionProfiles

/-- The density, ordinary structural approximation, full profile
homeomorphism, and fixed finite-profile stability conclusions. -/
structure Specification (F : Finset (FiniteGraph 3)) (s : ℕ)
    (H : Finset (FiniteGraph (s + 3))) : Prop where
  density : familyTuranDensity H =
    (27 * ((s + 3).factorial : ℝ) / (6 * (s + 3 : ℝ) ^ (s + 3))) *
      familyTuranDensity F
  ordinary : ∀ (n : ℕ → ℕ) (G : ∀ i, RGraph (Fin (n i)) (s + 3)),
    (∀ i, 0 < n i) → Tendsto n atTop atTop → (∀ i, familyFree H (G i)) →
    Tendsto (fun i => (RGraph.oneEdge (s + 3)).homDensity (G i))
      atTop (𝓝 (familyTuranDensity H)) →
    ∃ (θ : ∀ i, Fin (n i) → Role s)
      (J : ∀ i, RGraph (DataVertex (θ i)) 3),
      (∀ i, familyHomFree F (J i)) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (suspendedProduct (θ i) (J i)))
        atTop (𝓝 0) ∧
      (∀ j : Fin s, Tendsto (fun i =>
        ((Finset.univ.filter (fun v => θ i v = .inl j)).card : ℝ) / n i)
          atTop (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto (fun i => ((dataSet (θ i)).card : ℝ) / n i)
        atTop (𝓝 (3 / (s + 3 : ℝ))) ∧
      Tendsto (fun i => (dataSet (θ i)).card) atTop atTop ∧
      Tendsto (fun i => (RGraph.oneEdge 3).homDensity (J i))
        atTop (𝓝 (familyTuranDensity F))
  profiles : ∃ e : SetFamily.extremalProfiles F ≃ₜ SetFamily.extremalProfiles H,
    ∀ W, (e W).val = profileMap s W.val
  stability : ∀ (k : ℕ) (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
      (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z),
    BalancedCounts z d → StableWithPattern F P d →
    BalancedCounts (numberedSuspensionWeight s z) (numberedSuspensionCounts s z hz) ∧
    StableWithPattern H (numberedSuspension P s) (numberedSuspensionCounts s z hz)

/-- All four conclusions hold for the explicitly constructed output family. -/
theorem outputFamily_specification (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    Specification F s (outputFamily F s) := by
  refine ⟨outputFamily_density_formula F hedges s, ?_,
    ⟨extremalHomeomorph F s hedges hμ₀ hμ,
      extremalHomeomorph_apply F s hedges hμ₀ hμ⟩, ?_⟩
  · intro n G hn hsize hG hlim
    have hfac : ((s + 3).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hval : Tendsto (fun i => ((G i).edges.card : ℝ) /
        (Fintype.card (Fin (n i)) : ℝ) ^ (s + 3)) atTop (𝓝 (optimum F s)) := by
      have h := hlim.div_const ((s + 3).factorial : ℝ)
      rw [outputFamily_density_eq F hedges s, mul_div_cancel_left₀ _ hfac] at h
      convert h using 1
      funext i
      rw [RGraph.oneEdge_homDensity, div_right_comm, mul_div_cancel_left₀ _ hfac]
    obtain ⟨G', θ, _, _, hfree, hedit, hroot, hdata, hdsize, hdensity⟩ :=
      ordinary_structural_approximation F s hedges hμ₀ hμ G hG
        (by simpa only [Fintype.card_fin] using hn) atTop
        (by simpa only [Fintype.card_fin] using hsize) hval
    refine ⟨θ, fun i => dataGraph (G' i) (θ i), hfree, ?_, ?_, ?_, hdsize, ?_⟩
    · simpa only [suspendedProduct_dataGraph_eq_completion] using hedit
    · simpa only [Fintype.card_fin] using hroot
    · simpa only [Fintype.card_fin] using hdata
    · simpa only [RGraph.oneEdge_homDensity, DataVertex, Fintype.card_coe,
        show (Nat.factorial 3 : ℝ) = 6 by norm_num] using hdensity
  · intro k P z d hz hd hstable
    exact ⟨numberedSuspensionCounts_balanced s z hz,
      stableWithPattern_suspension F s hedges hμ₀ hμ P z d hz hd hstable⟩

/-- V5 structural suspension: there is a finite family with all four
stated properties. The witness is the executable `outputFamily F s`. -/
theorem structural_suspension (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    ∃ H : Finset (FiniteGraph (s + 3)), Specification F s H :=
  ⟨outputFamily F s, outputFamily_specification F s hedges hμ₀ hμ⟩

end TuranUniversality.StructuralSuspension
