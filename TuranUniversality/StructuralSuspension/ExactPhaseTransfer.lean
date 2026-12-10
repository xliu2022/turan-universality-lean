module

public import TuranUniversality.StructuralSuspension.PhaseTransfer
public import TuranUniversality.StructuralSuspension.FiniteProfileStability
public import TuranUniversality.StructuralSuspension.StabilityProfileUniqueness
public import TuranUniversality.RegistryStructuralV5Statement

@[expose] public section

/-!
# The exact V5 phase coordinates and fixed profile survive suspension

The input is the actual three-uniform ordinary extremal space. The output
uses the previously constructed finite family `outputFamily F s`. This
transfer preserves both individual test coordinates, not only their
difference, and identifies the fixed numbered finite profile from its
original-vertex edge-edit approximation.

The three-uniform classification and the rigid-test hypotheses remain
explicit inputs. This file does not construct the missing three-uniform
machine compiler or prove coded primitive recursiveness of suspension.
-/

namespace TuranUniversality.StructuralSuspension

open Registry.Structural Registry.StructuralV5 SuspensionProfiles

/-- Exact two-phase transfer for the V5 target. The same positive
coefficient multiplies the nonzero coordinate in either phase. -/
theorem exactTwoPhases_suspension
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (P A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) (hphases : ExactTwoPhases F P A B) :
    ExactTwoPhases (outputFamily F s) P (suspensionTest s A) (suspensionTest s B) := by
  obtain ⟨c, hc, phase, hcover, hdis, hphase⟩ := hphases
  have hμ' : (3 : ℝ) / 4 < familyTuranDensity F := hμ₀.trans_le hμ
  have hsub (b : Bool) : phase b ⊆ SetFamily.extremalProfiles F := by
    intro W hW
    rw [hcover]
    cases b with
    | false => exact Or.inl hW
    | true => exact Or.inr hW
  refine ⟨separatorFactor s A.1 * c, mul_pos (separatorFactor_pos s A.1) hc,
    fun b => profileMap s '' phase b, ?_, ?_, ?_⟩
  · rw [extremalProfiles_eq_image F s hedges hμ₀ hμ, hcover, Set.image_union]
  · apply Set.disjoint_left.mpr
    rintro Z ⟨U, hU, hUZ⟩ ⟨W, hW, hWZ⟩
    have heq := extremal_profileMap_injOn F s hμ' (hsub false hU) (hsub true hW)
      (hUZ.trans hWZ.symm)
    exact Set.disjoint_left.mp hdis hU (heq ▸ hW)
  · intro b
    obtain ⟨hcompact, hnonempty, ⟨ehome⟩, hcoordinates⟩ := hphase b
    refine ⟨hcompact.image (continuous_profileMap s), hnonempty.image _,
      ⟨ehome.trans (compactPhaseHomeomorph F s hμ' (phase b) hcompact (hsub b))⟩, ?_⟩
    rintro Z ⟨W, hW, rfl⟩
    exact profileMap_phase_coordinates s W (hsub b hW).1.1 A B hA hAno hB hBno horder
      b c (hcoordinates W hW).1 (hcoordinates W hW).2

/-- The fixed suspended finite profile is the exact ordinary suspension
of the inner profile. Its equality is derived from the two genuine
extremal-space descriptions, using actual edit stability. -/
theorem stableProfile_suspension_identification
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {k : ℕ} (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
    (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (hstable : StableWithPattern F P d) :
    (numberedSuspension P s).profile (numberedSuspensionWeight s z) =
      profileMap s (P.profile z) ∧
    SetFamily.extremalProfiles (outputFamily F s) =
      {(numberedSuspension P s).profile (numberedSuspensionWeight s z)} := by
  have hinner := extremalProfiles_singleton_of_stableWithPattern F (by decide) hedges
    P z d hz hd hstable
  have himage := singleton_extremalProfiles_suspension F s hedges hμ₀ hμ (P.profile z) hinner
  have houter := extremalProfiles_singleton_of_stableWithPattern (outputFamily F s)
    (by omega) (fun _ h => outputFamily_has_edges F hedges s h)
    (numberedSuspension P s) (numberedSuspensionWeight s z)
    (numberedSuspensionCounts s z hz) (numberedSuspensionWeight_probability s z hz)
    (numberedSuspensionCounts_balanced s z hz)
    (stableWithPattern_suspension F s hedges hμ₀ hμ P z d hz hd hstable)
  exact ⟨Set.singleton_injective (houter.symm.trans himage), houter⟩

/-- Both vanishing test coordinates transfer to the precise fixed
numbered profile used by the ordinary edge-edit stability theorem. -/
theorem stableProfile_zero_coordinates_suspension
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {k : ℕ} (P : FiniteRolePattern (Fin k) 3) (z : Fin k → ℝ)
    (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z) (hd : BalancedCounts z d)
    (hstable : StableWithPattern F P d) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (hfirst : P.profile z A = 0) (hsecond : P.profile z B = 0) :
    (numberedSuspension P s).profile (numberedSuspensionWeight s z) (suspensionTest s A) = 0 ∧
    (numberedSuspension P s).profile (numberedSuspensionWeight s z) (suspensionTest s B) = 0 := by
  have heq := (stableProfile_suspension_identification F s hedges hμ₀ hμ P z d hz hd hstable).1
  have hext := extremalProfiles_singleton_of_stableWithPattern F (by decide) hedges
    P z d hz hd hstable
  have hmem : P.profile z ∈ SetFamily.extremalProfiles F := hext.symm ▸ Set.mem_singleton _
  rw [heq, profileMap_suspension s (P.profile z) hmem.1.1 A hA hAno,
    profileMap_suspension s (P.profile z) hmem.1.1 B hB hBno, hfirst, hsecond]
  exact ⟨mul_zero _, mul_zero _⟩

end TuranUniversality.StructuralSuspension
