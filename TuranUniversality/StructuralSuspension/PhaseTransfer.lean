module

public import TuranUniversality.StructuralSuspension.ProfileTopology
public import TuranUniversality.StructuralSuspension.SeparatorTransfer
public import TuranUniversality.RegistryStructuralStatement

@[expose] public section

/-! # Suspension preserves the complete two-phase classification

The finite tests and phase spaces here are the actual ordinary ones.
Each phase retains its homeomorphism to the original inner extremal
space, and the common separator amplitude is multiplied by the exact
positive suspension coefficient. This is a transfer theorem; it does
not supply a new three-uniform structural base construction.
-/

namespace TuranUniversality.StructuralSuspension.SuspensionProfiles

open Registry.Structural

/-- A unique inner extremal profile stays unique after suspension. -/
theorem singleton_extremalProfiles_suspension
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (W : SetFamily.Profile 3) (hW : SetFamily.extremalProfiles F = {W}) :
    SetFamily.extremalProfiles (outputFamily F s) = {profileMap s W} := by
  rw [extremalProfiles_eq_image F s hedges hμ₀ hμ, hW, Set.image_singleton]

/-- A compact subset of the inner extremal space is homeomorphic to its
actual suspended image under the proved suspension map. -/
noncomputable def compactPhaseHomeomorph
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hμ : (3 : ℝ) / 4 < familyTuranDensity F)
    (C : Set (SetFamily.Profile 3)) (hC : IsCompact C)
    (hCF : C ⊆ SetFamily.extremalProfiles F) :
    C ≃ₜ (profileMap s '' C) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let e := Equiv.Set.imageOfInjOn (profileMap s) C
    (fun _ hU _ hV h => extremal_profileMap_injOn F s hμ (hCF hU) (hCF hV) h)
  have he : Continuous e :=
    ((continuous_profileMap s).comp continuous_subtype_val).subtype_mk
      (fun W : C => show profileMap s W.val ∈ profileMap s '' C from
        ⟨W.val, W.property, rfl⟩)
  exact he.homeoOfEquivCompactToT2

/-- Full two-phase transfer, including each phase homeomorphism and the
homeomorphism from two disjoint copies of the original inner space. -/
theorem twoPhases_suspension
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (P A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) (hphases : TwoPhases F P A B) :
    TwoPhases (outputFamily F s) P (suspensionTest s A) (suspensionTest s B) := by
  obtain ⟨c, hc, phase, hcover, hdis, hphase, ⟨eall⟩⟩ := hphases
  have hμ' : (3 : ℝ) / 4 < familyTuranDensity F := hμ₀.trans_le hμ
  have hsub (b : Bool) : phase b ⊆ SetFamily.extremalProfiles F := by
    intro W hW
    rw [hcover]
    cases b with
    | false => exact Or.inl hW
    | true => exact Or.inr hW
  refine ⟨separatorFactor s A.1 * c, mul_pos (separatorFactor_pos s A.1) hc,
    fun b => profileMap s '' phase b, ?_, ?_, ?_, ?_⟩
  · rw [extremalProfiles_eq_image F s hedges hμ₀ hμ, hcover, Set.image_union]
  · apply Set.disjoint_left.mpr
    rintro Z ⟨U, hU, hUZ⟩ ⟨W, hW, hWZ⟩
    have heq := extremal_profileMap_injOn F s hμ' (hsub false hU) (hsub true hW)
      (hUZ.trans hWZ.symm)
    exact Set.disjoint_left.mp hdis hU (heq ▸ hW)
  · intro b
    obtain ⟨hcompact, hnonempty, ⟨ehome⟩, hsep⟩ := hphase b
    refine ⟨hcompact.image (continuous_profileMap s), hnonempty.image _,
      ⟨ehome.trans (compactPhaseHomeomorph F s hμ' (phase b) hcompact (hsub b))⟩, ?_⟩
    rintro Z ⟨W, hW, rfl⟩
    exact profileMap_separator_values s W (hsub b hW).1.1 A B hA hAno hB hBno horder
      b c (hsep W hW)
  · exact ⟨eall.trans (extremalHomeomorph F s hedges hμ₀ hμ)⟩

end TuranUniversality.StructuralSuspension.SuspensionProfiles
