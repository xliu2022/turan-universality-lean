module

public import TuranUniversality.StructuralSuspension.FreePolynomialBound
public import TuranUniversality.StructuralSuspension.Parameters
public import TuranUniversality.Density.FamilyHomUpper

@[expose] public section

/-! # Exact ordinary density of the direct canonical family

Every actual homomorphism-free inner template has a canonical suspension.
Its optimal suspension weights give a lower bound for the output density.
The finite-family homomorphism upper bridge then recovers the full inner
ordinary Turán density. Combining this lower bound with compression gives
the exact density as soon as the explicit pair-covering cutoff is met.

The default effective output family satisfies that cutoff by construction;
neither its finite enumeration nor its density formula assumes a supplied
numerical value for the inner density.
-/

namespace TuranUniversality.StructuralSuspension

/-- Suspending all actual inner templates proves the lower bound for
every cutoff, before any structural sufficiency is imposed on it. -/
theorem canonicalFamily_density_lower
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) :
    ((s + 3).factorial : ℝ) *
        (MassConvergence.cap s * (familyTuranDensity F / 6)) ≤
      familyTuranDensity (canonicalFamily F s M) := by
  let c : ℝ := ((s + 3).factorial : ℝ) * MassConvergence.cap s / 6
  let d : ℝ := familyTuranDensity (canonicalFamily F s M)
  have hc : 0 < c := by
    apply div_pos _ (by norm_num)
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (MassConvergence.cap_pos s)
  have hd : 0 ≤ d := familyTuranDensity_nonneg _
  have hinner : familyTuranDensity F ≤ d / c := by
    apply familyTuranDensity_upper_of_homFree F hedges (d / c) (div_nonneg hd hc.le)
    intro n G hfree
    by_cases hn : n = 0
    · subst n
      simpa [RGraph.oneEdge_homDensity] using div_nonneg hd hc.le
    · let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let x : Fin n → ℝ := fun _ => (Fintype.card (Fin n) : ℝ)⁻¹
      have hx : ProbabilityWeights x := probabilityWeights_uniform
      have hcan : Canonical F (G.suspension s) :=
        (admissibleFamily_suspension F G hfree s).canonical hedges
      have hout := familyTuranDensity_lower_of_homFree (canonicalFamily F s M)
        (G.suspension s) (hcan.familyHomFree M)
        (RGraph.suspensionWeights s x) (RGraph.suspensionWeights_probability s x hx)
      rw [G.suspensionWeights_value] at hout
      have hvalue : ((s + 3).factorial : ℝ) *
          (27 / (s + 3 : ℝ) ^ (s + 3) * G.edgePolynomial x) =
          c * (RGraph.oneEdge 3).homDensity G := by
        rw [G.oneEdge_homDensity_polynomial]
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num]
        dsimp only [c, x, MassConvergence.cap]
        ring
      rw [hvalue] at hout
      apply (le_div_iff₀ hc).mpr
      simpa [mul_comm] using hout
  calc
    ((s + 3).factorial : ℝ) *
        (MassConvergence.cap s * (familyTuranDensity F / 6)) =
        familyTuranDensity F * c := by dsimp only [c]; ring
    _ ≤ d := (le_div_iff₀ hc).mp hinner

/-- Exact ordinary density for every sufficiently large explicit cutoff. -/
theorem canonicalFamily_density_eq
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3)
      (familyObstructionBound (s + 3) F) ≤ M) :
    familyTuranDensity (canonicalFamily F s M) =
      ((s + 3).factorial : ℝ) *
        (MassConvergence.cap s * (familyTuranDensity F / 6)) :=
  le_antisymm (canonicalFamily_density_upper F s M hedges hM)
    (canonicalFamily_density_lower F s M hedges)

/-- The default output is a finite enumeration determined by the input
graphs and the uniformity, with the claimed ordinary Turán density. -/
theorem outputFamily_density_eq
    (F : Finset (FiniteGraph 3)) (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ) :
    familyTuranDensity (outputFamily F s) = ((s + 3).factorial : ℝ) * optimum F s :=
  canonicalFamily_density_eq F s (outputCutoff F s) hedges (pairCutoff_le_outputCutoff F s)

theorem outputFamily_density_formula
    (F : Finset (FiniteGraph 3)) (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ) :
    familyTuranDensity (outputFamily F s) =
      (27 * ((s + 3).factorial : ℝ) / (6 * (s + 3 : ℝ) ^ (s + 3))) *
        familyTuranDensity F := by
  rw [outputFamily_density_eq F hedges s, optimum_eq]
  ring

end TuranUniversality.StructuralSuspension
