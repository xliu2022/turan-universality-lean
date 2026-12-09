module

public import TuranUniversality.StructuralSuspension.SuspensionProfiles
public import TuranUniversality.StructuralSuspension.SuspensionRecovery
public import TuranUniversality.StructuralSuspension.FrameDensity
public import TuranUniversality.Structural.ProfileSupport

@[expose] public section

/-! # Exact recovery from the continuous suspension profile map

The finite weighted identities extend to the actual ordinary limit space
by closedness. Every suspended source is relabelled with `FiniteGraph.ofRGraph`,
and its coordinate is identified using the proved source relabelling identity.
The positive tetrahedron coordinate then permits division and recovers all
tests without isolated vertices. Source-support reduction determines the
remaining coordinates.
-/

namespace TuranUniversality.StructuralSuspension.SuspensionProfiles

open RGraph

private theorem closed_property_of_limit {P : SetFamily.Profile 3 → Prop}
    (hc : IsClosed {W | P W})
    (hf : ∀ (J : FiniteGraph 3) (x : Fin J.1 → ℝ), ProbabilityWeights x →
      P (SetFamily.weightedProfile J.2 x))
    (W : SetFamily.Profile 3) (hW : SetFamily.IsLimitProfile W) : P W := by
  change W ∈ closure (SetFamily.finiteProfiles 3) at hW
  rw [← SetFamily.closure_weightedFiniteProfiles] at hW
  apply closure_minimal _ hc hW
  rintro Z ⟨J, x, hx, rfl⟩
  exact hf J x hx

/-- The actual suspended test, relabelled on a finite ordinal. -/
noncomputable def suspensionTest (s : ℕ) (B : FiniteGraph 3) : FiniteGraph (s + 3) :=
  FiniteGraph.ofRGraph (B.2.suspension s)

def frameDataTest : FiniteGraph 3 := ⟨4, clique (Fin 4) 3⟩

noncomputable def frameTest (s : ℕ) : FiniteGraph (s + 3) :=
  suspensionTest s frameDataTest

/-- The tetrahedron and data test have disjoint complete vertex carriers. -/
noncomputable def recoveryTest (s : ℕ) (A : FiniteGraph 3) : FiniteGraph (s + 3) :=
  FiniteGraph.ofRGraph ((recoveryData A.2).suspension s)

/-- The full rigid-test factorization holds on every ordinary limit profile. -/
theorem profileMap_suspension (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (B : FiniteGraph 3)
    (hB : B.2.NoExactTransversal) (hno : Uniformity.NoIsolates B.2) :
    profileMap s W (suspensionTest s B) =
      (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
        (3 / (s + 3 : ℝ)) ^ B.1 * W B := by
  apply closed_property_of_limit
    (isClosed_eq ((continuous_apply _).comp (continuous_profileMap s))
      (continuous_const.mul (continuous_apply B))) _ W hW
  intro J x hx
  change profileMap s (SetFamily.weightedProfile J.2 x) (suspensionTest s B) =
    (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
      (3 / (s + 3 : ℝ)) ^ B.1 * SetFamily.weightedProfile J.2 x B
  rw [profileMap_weightedProfile s J.2 x hx]
  change (FiniteGraph.ofRGraph (B.2.suspension s)).2.weightedHomDensity
      (J.2.suspension s) (suspensionWeights s x) =
    (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
      (3 / (s + 3 : ℝ)) ^ B.1 * B.2.weightedHomDensity J.2 x
  rw [weightedHomDensity_source_ofRGraph _ _ _ (suspensionWeights_probability s x hx).2]
  simpa only [Fintype.card_fin] using
    weightedHomDensity_suspension_balanced s B.2 J.2 hB hno x

theorem profileMap_frame (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) :
    profileMap s W (frameTest s) =
      (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
        (3 / (s + 3 : ℝ)) ^ 4 * W frameDataTest :=
  profileMap_suspension s W hW frameDataTest
    clique_four_noExactTransversal clique_four_incident

/-- The union bound for the true tetrahedron coordinate extends to every
ordinary limit profile. -/
theorem frameDataTest_lower (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) :
    4 * W (SetFamily.edgeTest 3) - 3 ≤ W frameDataTest := by
  apply closed_property_of_limit
    (isClosed_le ((continuous_const.mul (continuous_apply _)).sub continuous_const)
      (continuous_apply frameDataTest)) _ W hW
  intro J x hx
  change 4 * (oneEdge 3).weightedHomDensity J.2 x - 3 ≤
    (clique (Fin 4) 3).weightedHomDensity J.2 x
  rw [weightedHomDensity_oneEdge]
  simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num] using
    weightedHomDensity_tetrahedron_lower J.2 x hx

theorem profileMap_frame_pos (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (hμ : (3 : ℝ) / 4 < W (SetFamily.edgeTest 3)) :
    0 < profileMap s W (frameTest s) := by
  have hframe : 0 < W frameDataTest := by
    have h := frameDataTest_lower W hW
    linarith
  rw [profileMap_frame s W hW]
  positivity

/-- The numerator identity is polynomial, so it passes to the entire
limit space without any lower bound on the frame coordinate. -/
theorem profileMap_recovery (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A : FiniteGraph 3)
    (hA : Uniformity.NoIsolates A.2) :
    profileMap s W (recoveryTest s A) =
      (3 / (s + 3 : ℝ)) ^ A.1 * profileMap s W (frameTest s) * W A := by
  apply closed_property_of_limit
    (isClosed_eq ((continuous_apply _).comp (continuous_profileMap s))
      ((continuous_const.mul ((continuous_apply _).comp (continuous_profileMap s))).mul
        (continuous_apply A))) _ W hW
  intro J x hx
  change profileMap s (SetFamily.weightedProfile J.2 x) (recoveryTest s A) =
    (3 / (s + 3 : ℝ)) ^ A.1 *
      profileMap s (SetFamily.weightedProfile J.2 x) (frameTest s) *
        SetFamily.weightedProfile J.2 x A
  simp only [profileMap_weightedProfile s J.2 x hx]
  change (FiniteGraph.ofRGraph ((recoveryData A.2).suspension s)).2.weightedHomDensity
      (J.2.suspension s) (suspensionWeights s x) =
    (3 / (s + 3 : ℝ)) ^ A.1 *
      (FiniteGraph.ofRGraph ((clique (Fin 4) 3).suspension s)).2.weightedHomDensity
        (J.2.suspension s) (suspensionWeights s x) * A.2.weightedHomDensity J.2 x
  rw [weightedHomDensity_source_ofRGraph _ _ _ (suspensionWeights_probability s x hx).2,
    weightedHomDensity_source_ofRGraph _ _ _ (suspensionWeights_probability s x hx).2]
  simpa only [Fintype.card_fin] using
    weightedHomDensity_recovery_suspension s A.2 J.2 hA x

/-- Explicit inverse coordinate, whenever the actual image frame is nonzero. -/
theorem profileMap_recovery_ratio (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A : FiniteGraph 3)
    (hA : Uniformity.NoIsolates A.2) (hframe : profileMap s W (frameTest s) ≠ 0) :
    W A = ((s + 3 : ℝ) / 3) ^ A.1 *
      (profileMap s W (recoveryTest s A) / profileMap s W (frameTest s)) := by
  rw [profileMap_recovery s W hW A hA]
  have hscale : ((s + 3 : ℝ) / 3) ^ A.1 * (3 / (s + 3 : ℝ)) ^ A.1 = 1 := by
    rw [← mul_pow]
    have hbase : ((s + 3 : ℝ) / 3) * (3 / (s + 3 : ℝ)) = 1 := by field_simp
    rw [hbase, one_pow]
  have hquot : ((3 / (s + 3 : ℝ)) ^ A.1 * profileMap s W (frameTest s) * W A) /
      profileMap s W (frameTest s) = (3 / (s + 3 : ℝ)) ^ A.1 * W A := by
    field_simp
  rw [hquot, ← mul_assoc, hscale, one_mul]

/-- Positive edge density above `3/4` makes the entire suspension profile
injective; isolated source vertices are handled by support reduction. -/
theorem profileMap_injOn (s : ℕ) : Set.InjOn (profileMap s)
    {W : SetFamily.Profile 3 | SetFamily.IsLimitProfile W ∧
      (3 : ℝ) / 4 < W (SetFamily.edgeTest 3)} := by
  intro W hW Z hZ heq
  apply SetFamily.IsLimitProfile.ext_of_noIsolates W Z hW.1 hZ.1
  intro A _ hA
  rw [profileMap_recovery_ratio s W hW.1 A hA (profileMap_frame_pos s W hW.1 hW.2).ne',
    profileMap_recovery_ratio s Z hZ.1 A hA (profileMap_frame_pos s Z hZ.1 hZ.2).ne', heq]

theorem extremal_profileMap_injOn (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hμ : (3 : ℝ) / 4 < familyTuranDensity F) :
    Set.InjOn (profileMap s) (SetFamily.extremalProfiles F) := by
  intro W hW Z hZ heq
  apply profileMap_injOn s (x₁ := W) (x₂ := Z) _ _ heq
  · exact ⟨hW.1.1, by rw [hW.2]; exact hμ⟩
  · exact ⟨hZ.1.1, by rw [hZ.2]; exact hμ⟩

end TuranUniversality.StructuralSuspension.SuspensionProfiles
