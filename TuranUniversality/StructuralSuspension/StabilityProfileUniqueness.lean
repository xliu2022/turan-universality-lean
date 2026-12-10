module

public import TuranUniversality.StructuralSuspension.StablePatternTransport
public import TuranUniversality.Structural.ExtremalProfileSequences
public import TuranUniversality.Density.FiniteProfiles

@[expose] public section

/-!
# Original-vertex edit stability identifies the ordinary extremal profile

Balanced class counts force their proportions to converge to the prescribed
weights. Vanishing edge-edit distance then transfers every homomorphism
coordinate from the finite pattern to the original free graphs. Thus the
ordinary extremal space is exactly the stated profile, with no independent
profile-identification hypothesis.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Registry.Structural PartitionRounding Density

private theorem uniform_pushforward {n k : ℕ} (ρ : Fin n → Fin k) (a : Fin k) :
    pushforwardWeight ρ (fun _ => (n : ℝ)⁻¹) a = (fiberSize ρ a : ℝ) / n := by
  simp [pushforwardWeight, Fintype.card_subtype, fiberSize, div_eq_mul_inv]

private theorem uniform_squared_sum (n : ℕ) :
    ∑ _v : Fin n, ((n : ℝ)⁻¹)^2 = (n : ℝ)⁻¹ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- Every ordinary extremal profile is the fixed pattern profile whenever
ordinary near-extremizers admit the actual prescribed edge edits. -/
theorem extremalProfile_eq_of_stableWithPattern {r k : ℕ}
    (F : Finset (FiniteGraph r)) (P : FiniteRolePattern (Fin k) r)
    (z : Fin k → ℝ) (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z)
    (hd : BalancedCounts z d) (hstable : StableWithPattern F P d)
    (W : SetFamily.Profile r) (hW : W ∈ SetFamily.extremalProfiles F) :
    W = P.profile z := by
  obtain ⟨G, hpos, hfree, hsize, hprof, hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence F W hW
  obtain ⟨ρ, hcounts, hedit⟩ := hstable (fun i => (G i).1) (fun i => (G i).2)
    hpos hsize (fun i => familyHomFree_free F _ (hfree i)) hedge
  let x (i : ℕ) (_ : Fin (G i).1) : ℝ := ((G i).1 : ℝ)⁻¹
  have hx (i : ℕ) : ProbabilityWeights (x i) := by
    have hp : (0 : ℝ) < (G i).1 := by exact_mod_cast hpos i
    exact ⟨fun _ => inv_nonneg.mpr hp.le, by simp [x, hp.ne']⟩
  have hmass : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simpa only [x, uniform_pushforward, hcounts] using
      balancedCounts_ratio_tendsto z d hz hd (fun i => (G i).1) hsize a
  have hsquare : Tendsto (fun i => ∑ v : Fin (G i).1, (x i v)^2) atTop (𝓝 0) := by
    simp only [x, uniform_squared_sum]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  have hpattern := P.weightedProfile_tendsto ρ x hx atTop z hmass hsquare
  have hweighted : Tendsto (fun i => SetFamily.weightedProfile (G i).2 (x i))
      atTop (𝓝 W) := by
    simpa only [x, SetFamily.weightedProfile_uniform] using hprof
  funext A
  have hsmall : Tendsto (fun i => ((G i).2.edgeSymmDifference
      (P.graph (ρ i))).edgePolynomial (x i)) atTop (𝓝 0) := by
    simpa only [x, RGraph.normalizedEditDistance_eq_polynomial, Fintype.card_fin] using hedit
  have hdifference := A.2.weightedHomDensity_sub_tendsto_zero_of_mismatch
    (fun i => (G i).2) (fun i => P.graph (ρ i)) x hx atTop hsmall
  have hlimit := ((tendsto_pi_nhds.mp hweighted) A).sub ((tendsto_pi_nhds.mp hpattern) A)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlimit hdifference)

/-- The standard nonemptiness theorem upgrades the pointwise
identification to equality of the entire ordinary extremal space. -/
theorem extremalProfiles_singleton_of_stableWithPattern {r k : ℕ}
    (F : Finset (FiniteGraph r)) (hr : 0 < r)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (P : FiniteRolePattern (Fin k) r) (z : Fin k → ℝ) (d : ℕ → Fin k → ℕ)
    (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (hstable : StableWithPattern F P d) :
    SetFamily.extremalProfiles F = {P.profile z} := by
  have hpoint := extremalProfile_eq_of_stableWithPattern F P z d hz hd hstable
  ext W
  constructor
  · intro hW
    exact Set.mem_singleton_iff.mpr (hpoint W hW)
  · intro hW
    obtain ⟨U, hU⟩ := SetFamily.extremalProfiles_nonempty F hr hedges
    have hUP := hpoint U hU
    have hWP := Set.mem_singleton_iff.mp hW
    simpa only [hUP, hWP] using hU

end TuranUniversality.StructuralSuspension
