module

public import TuranUniversality.StructuralSuspension.OrdinaryStructure
public import TuranUniversality.StructuralSuspension.DensityScaling
public import TuranUniversality.StructuralSuspension.StablePatternTransport
public import TuranUniversality.StructuralSuspension.FiniteProfileSuspension
public import TuranUniversality.Density.FiniteProfileRounding
public import TuranUniversality.Density.FiniteProfileRelabel
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Transfer of actual finite-profile edit stability

The hypothesis is the existing public `StableWithPattern`, with fixed
balanced counts. It is applied to the actual data graphs. Exact suspended
product identities transfer the inner edits to the original outer carrier;
the resulting role proportions converge to the balanced suspended weights.
Finally the existing rounding theorem gives one fixed choice of floor/ceil
counts and the same public stability predicate for the output family.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Partition Registry.Structural PartitionRounding Density

universe u

private theorem suspensionRole_data_fraction
    {V R : Type*} [DecidableEq V] [Fintype V] [DecidableEq R] {s : ℕ}
    (θ : V → Role s) (ρ : DataVertex θ → R) (a : R) :
    (fiberSize (suspensionRole θ ρ) (.inr a) : ℝ) / Fintype.card V =
      ((fiberSize ρ a : ℝ) / Fintype.card (DataVertex θ)) *
        (((dataSet θ).card : ℝ) / Fintype.card V) := by
  rw [fiberSize, suspensionRole_data_count]
  change ((fiberSize ρ a : ℝ) / Fintype.card V) = _
  simp only [DataVertex, Fintype.card_coe]
  by_cases hD : (dataSet θ).card = 0
  · have hf : fiberSize ρ a = 0 := by
      apply Nat.eq_zero_of_le_zero
      have h := Finset.card_le_univ (Finset.univ.filter (fun w : DataVertex θ => ρ w = a))
      simpa only [fiberSize, DataVertex, Fintype.card_coe, hD] using h
    simp only [hf, hD, Nat.cast_zero, zero_div, zero_mul]
  · rw [← mul_div_assoc, div_mul_cancel₀ _ (by exact_mod_cast hD)]

/-- A fixed inner finite profile gives one fixed suspended multiset
pattern, with the correct limiting proportions and actual outer edits. -/
theorem finite_profile_approximation
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {k : ℕ} (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
    (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (hstable : StableWithPattern F P d)
    {V : ℕ → Type u} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) (s + 3))
    (hG : ∀ i, familyFree (outputFamily F s) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i))
    (hsize : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (V i) : ℝ) ^ (s + 3)) atTop (𝓝 (optimum F s))) :
    ∃ η : ∀ i, V i → Fin s ⊕ Fin k,
      (∀ a, Tendsto (fun i => (fiberSize (η i) a : ℝ) / Fintype.card (V i))
        atTop (𝓝 (RGraph.suspensionWeights s z a))) ∧
      Tendsto (fun i => (G i).normalizedEditDistance ((P.suspension s).graph (η i)))
        atTop (𝓝 0) := by
  obtain ⟨H, θ, _, _, hfree, hedit, hroot, hdata, hdsize, hdensity⟩ :=
    ordinary_structural_approximation F s hedges hμ₀ hμ G hG hn atTop hsize hlim
  have hinner : Tendsto (fun i => (RGraph.oneEdge 3).homDensity (dataGraph (H i) (θ i)))
      atTop (𝓝 (familyTuranDensity F)) := by
    simpa only [RGraph.oneEdge_homDensity, DataVertex, Fintype.card_coe,
      show (Nat.factorial 3 : ℝ) = 6 by norm_num] using hdensity
  obtain ⟨ρ, _, hρedit, hρmass⟩ := stableWithPattern_finite_carrier
    F P z d hstable hz hd (fun i => dataGraph (H i) (θ i))
      (fun i => familyHomFree_free F _ (hfree i))
      (by simpa only [DataVertex, Fintype.card_coe] using hdsize) hinner
  refine ⟨fun i => suspensionRole (θ i) (ρ i), ?_, ?_⟩
  · intro a
    cases a with
    | inl j =>
      simpa only [fiberSize, suspensionRole_root_count, RGraph.suspensionWeights,
        Sum.elim_inl, one_div] using hroot j
    | inr a =>
      have h := (hρmass a).mul hdata
      simpa only [← suspensionRole_data_fraction, RGraph.suspensionWeights,
        Sum.elim_inr, mul_comm (z a)] using h
  · have hp := suspendedProduct_edit_tendsto_zero θ
      (fun i => dataGraph (H i) (θ i)) (fun i => P.graph (ρ i)) atTop hρedit
    have hp' : Tendsto (fun i => (completion (H i) (θ i)).normalizedEditDistance
        ((P.suspension s).graph (suspensionRole (θ i) (ρ i)))) atTop (𝓝 0) := by
      simpa only [suspendedProduct_dataGraph_eq_completion, suspension_graph_eq_product] using hp
    exact RGraph.normalizedEditDistance_tendsto_zero_trans G _ _ atTop hedit hp'

/-- Number the finitely many suspended roles for the public stability API. -/
def numberedSuspension {k : ℕ} (P : FiniteRolePattern (Fin k) 3) (s : ℕ) :
    FiniteRolePattern (Fin (s + k)) (s + 3) :=
  (P.suspension s).relabel finSumFinEquiv

noncomputable def numberedSuspensionWeight {k : ℕ} (s : ℕ) (z : Fin k → ℝ) :
    Fin (s + k) → ℝ :=
  pushforwardWeight finSumFinEquiv (RGraph.suspensionWeights s z)

theorem numberedSuspensionWeight_probability {k : ℕ} (s : ℕ) (z : Fin k → ℝ)
    (hz : ProbabilityWeights z) : ProbabilityWeights (numberedSuspensionWeight s z) :=
  pushforwardWeight_probability _ _ (RGraph.suspensionWeights_probability s z hz)

noncomputable def numberedSuspensionCounts {k : ℕ} (s : ℕ) (z : Fin k → ℝ)
    (hz : ProbabilityWeights z) : ℕ → Fin (s + k) → ℕ :=
  FiniteRolePattern.roundedCounts (numberedSuspensionWeight s z)
    (numberedSuspensionWeight_probability s z hz)

theorem numberedSuspensionCounts_balanced {k : ℕ} (s : ℕ) (z : Fin k → ℝ)
    (hz : ProbabilityWeights z) :
    BalancedCounts (numberedSuspensionWeight s z) (numberedSuspensionCounts s z hz) := by
  intro n
  exact ⟨FiniteRolePattern.roundedCounts_sum _ _ n,
    fun a => FiniteRolePattern.roundedCounts_floor_ceil _ _ n a⟩

/-- The same public finite-profile stability statement transfers to the
actual output family, with fixed balanced counts at every outer order. -/
theorem stableWithPattern_suspension
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {k : ℕ} (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
    (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (hstable : StableWithPattern F P d) :
    StableWithPattern (outputFamily F s) (numberedSuspension P s)
      (numberedSuspensionCounts s z hz) := by
  intro n G hn hsize hG hlim
  have hfac : ((s + 3).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hval : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (Fin (n i)) : ℝ) ^ (s + 3)) atTop (𝓝 (optimum F s)) := by
    have h := hlim.div_const ((s + 3).factorial : ℝ)
    rw [outputFamily_density_eq F hedges s, mul_div_cancel_left₀ _ hfac] at h
    convert h using 1
    funext i
    rw [RGraph.oneEdge_homDensity, div_right_comm, mul_div_cancel_left₀ _ hfac]
  obtain ⟨η, hmass, hedit⟩ := finite_profile_approximation F s hedges hμ₀ hμ
    P z d hz hd hstable G hG (by simpa only [Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin] using hsize) hval
  let ρ i := finSumFinEquiv ∘ η i
  have hρmass : ∀ a, Tendsto (fun i => (fiberSize (ρ i) a : ℝ) /
      Fintype.card (Fin (n i))) atTop (𝓝 (numberedSuspensionWeight s z a)) := by
    intro a
    simpa only [ρ, FiniteRolePattern.fiberSize_relabel, numberedSuspensionWeight,
      FiniteRolePattern.pushforward_equiv] using hmass (finSumFinEquiv.symm a)
  have hGρ : Tendsto (fun i => (G i).normalizedEditDistance
      ((numberedSuspension P s).graph (ρ i))) atTop (𝓝 0) := by
    simpa only [numberedSuspension, ρ, FiniteRolePattern.graph_relabel] using hedit
  obtain ⟨σ, hσ, _, hρσ⟩ := (numberedSuspension P s).round_presentations
    (by omega) ρ (by simpa only [Fintype.card_fin] using hn) atTop
    (by simpa only [Fintype.card_fin] using hsize)
    (numberedSuspensionWeight s z) (numberedSuspensionWeight_probability s z hz) hρmass
  refine ⟨σ, ?_, RGraph.normalizedEditDistance_tendsto_zero_trans G _ _ atTop hGρ hρσ⟩
  intro i a
  simpa only [Fintype.card_fin, numberedSuspensionCounts] using hσ i a

end TuranUniversality.StructuralSuspension
