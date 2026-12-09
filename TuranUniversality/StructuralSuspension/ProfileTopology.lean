module

public import TuranUniversality.StructuralSuspension.ProfileRecovery
public import TuranUniversality.StructuralSuspension.ProfileExtremal
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-! # A homeomorphism of the actual ordinary extremal spaces

The continuous suspension map is injective by the recovered coordinates and
surjective by the proved exhaustion of the outer extremal space. Compactness
of the ordinary inner space makes this bijection a homeomorphism. Its inverse
is given explicitly by the recovery ratio, with support reduction for tests
containing isolated vertices and value one for edgeless tests.
-/

namespace TuranUniversality.StructuralSuspension.SuspensionProfiles

/-- Balanced suspension identifies the entire two ordinary extremal spaces. -/
noncomputable def extremalHomeomorph (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F) :
    SetFamily.extremalProfiles F ≃ₜ SetFamily.extremalProfiles (outputFamily F s) := by
  letI : CompactSpace (SetFamily.extremalProfiles F) :=
    isCompact_iff_compactSpace.mp (SetFamily.isCompact_extremalProfiles F)
  let lift : SetFamily.extremalProfiles F → SetFamily.extremalProfiles (outputFamily F s) :=
    fun W => ⟨profileMap s W.val, profileMap_mem_extremal F hedges s W.val W.property⟩
  have hinj : Function.Injective lift := by
    intro W Z hWZ
    apply Subtype.ext
    exact extremal_profileMap_injOn F s (hμ₀.trans_le hμ)
      W.property Z.property (congrArg Subtype.val hWZ)
  have hsurj : Function.Surjective lift := by
    intro Z
    obtain ⟨W, hW, hZW⟩ := exists_inner_extremal F s hedges hμ₀ hμ Z.val Z.property
    exact ⟨⟨W, hW⟩, Subtype.ext hZW.symm⟩
  let e := Equiv.ofBijective lift ⟨hinj, hsurj⟩
  have he : Continuous e :=
    ((continuous_profileMap s).comp continuous_subtype_val).subtype_mk
      (fun W : SetFamily.extremalProfiles F =>
        profileMap_mem_extremal F hedges s W.val W.property)
  exact he.homeoOfEquivCompactToT2

@[simp] theorem extremalHomeomorph_apply (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (W : SetFamily.extremalProfiles F) :
    (extremalHomeomorph F s hedges hμ₀ hμ W).val = profileMap s W.val := rfl

/-- An actual outer extremal profile has a positive frame coordinate. -/
theorem extremal_frame_pos (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (Z : SetFamily.Profile (s + 3))
    (hZ : Z ∈ SetFamily.extremalProfiles (outputFamily F s)) : 0 < Z (frameTest s) := by
  obtain ⟨W, hW, rfl⟩ := exists_inner_extremal F s hedges hμ₀ hμ Z hZ
  apply profileMap_frame_pos s W hW.1.1
  rw [hW.2]
  exact hμ₀.trans_le hμ

/-- The inverse homeomorphism reads every test without isolated vertices
from two genuine outer coordinates. -/
theorem extremalHomeomorph_symm_apply_coordinate
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (Z : SetFamily.extremalProfiles (outputFamily F s)) (A : FiniteGraph 3)
    (hA : Uniformity.NoIsolates A.2) :
    ((extremalHomeomorph F s hedges hμ₀ hμ).symm Z).val A =
      ((s + 3 : ℝ) / 3) ^ A.1 * (Z.val (recoveryTest s A) / Z.val (frameTest s)) := by
  let W := (extremalHomeomorph F s hedges hμ₀ hμ).symm Z
  have hmap : profileMap s W.val = Z.val := by
    exact congrArg Subtype.val ((extremalHomeomorph F s hedges hμ₀ hμ).apply_symm_apply Z)
  have hframe : profileMap s W.val (frameTest s) ≠ 0 := by
    rw [hmap]
    exact (extremal_frame_pos F s hedges hμ₀ hμ Z.val Z.property).ne'
  change W.val A = _
  rw [profileMap_recovery_ratio s W.val W.property.1.1 A hA hframe, hmap]

/-- A coordinate formula defined on the whole outer profile space. On the
actual extremal space it is exactly the inverse homeomorphism. -/
noncomputable def recoveryProfile (s : ℕ) (Z : SetFamily.Profile (s + 3)) :
    SetFamily.Profile 3 := fun A =>
  if A.2.edges.Nonempty then
    ((s + 3 : ℝ) / 3) ^ (SetFamily.supportedTest A).1 *
      (Z (recoveryTest s (SetFamily.supportedTest A)) / Z (frameTest s))
  else 1

/-- Full explicit inverse, including all isolated and edgeless source tests. -/
theorem extremalHomeomorph_symm_eq_recoveryProfile
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (Z : SetFamily.extremalProfiles (outputFamily F s)) :
    ((extremalHomeomorph F s hedges hμ₀ hμ).symm Z).val = recoveryProfile s Z.val := by
  let W := (extremalHomeomorph F s hedges hμ₀ hμ).symm Z
  have hW : SetFamily.IsLimitProfile W.val := W.property.1.1
  funext A
  change W.val A = recoveryProfile s Z.val A
  by_cases hA : A.2.edges.Nonempty
  · rw [recoveryProfile, ite_eq_left hA, ← hW.supportedTest_value W.val A]
    exact extremalHomeomorph_symm_apply_coordinate F s hedges hμ₀ hμ Z
      (SetFamily.supportedTest A) (SetFamily.supportedTest_noIsolates A)
  · rw [recoveryProfile, ite_eq_right hA]
    exact hW.edgeless_value W.val A (Finset.not_nonempty_iff_eq_empty.mp hA)

end TuranUniversality.StructuralSuspension.SuspensionProfiles
