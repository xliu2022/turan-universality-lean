module

public import TuranUniversality.StructuralSuspension.FiniteExtension
public import TuranUniversality.StructuralSuspension.FamilyObstruction
public import TuranUniversality.StructuralSuspension.CanonicalFamily
public import TuranUniversality.StructuralSuspension.MassConvergence
public import TuranUniversality.Uniformity.Extensions

@[expose] public section

/-! # The explicit finite output family and its two obstruction cutoffs

The construction uses only the finite input graphs and the uniformity.
It never asks for the exact inner density. Input isolated vertices may
be retained: full forbidden homomorphisms are handled by the finite
obstruction proofs, and the resulting (possibly larger) cutoff is valid.
-/

namespace TuranUniversality.StructuralSuspension

/-- The edge-polynomial optimum, before multiplication by `(s + 3)!`. -/
noncomputable def optimum (F : Finset (FiniteGraph 3)) (s : ℕ) : ℝ :=
  MassConvergence.cap s * (familyTuranDensity F / 6)

theorem optimum_nonneg (F : Finset (FiniteGraph 3)) (s : ℕ) : 0 ≤ optimum F s :=
  MassConvergence.cap_mul_nonneg s (div_nonneg (familyTuranDensity_nonneg F) (by norm_num))

theorem optimum_pos (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hμ : 0 < familyTuranDensity F) : 0 < optimum F s :=
  MassConvergence.cap_mul_pos s (div_pos hμ (by norm_num))

theorem optimum_eq (F : Finset (FiniteGraph 3)) (s : ℕ) :
    optimum F s = 27 * familyTuranDensity F / (6 * (s + 3 : ℝ) ^ (s + 3)) := by
  unfold optimum MassConvergence.cap
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Both the local extension obstruction and pair-covering obstruction
fit below this completely explicit integer cutoff. -/
def outputCutoff (F : Finset (FiniteGraph 3)) (s : ℕ) : ℕ :=
  max (extensionCutoff s (Partition.failureEdgeBound F))
    (Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F))

theorem extensionCutoff_le_outputCutoff (F : Finset (FiniteGraph 3)) (s : ℕ) :
    extensionCutoff s (Partition.failureEdgeBound F) ≤ outputCutoff F s :=
  Nat.le_max_left _ _

theorem pairCutoff_le_outputCutoff (F : Finset (FiniteGraph 3)) (s : ℕ) :
    Uniformity.extensionBound (s + 3) (familyObstructionBound (s + 3) F) ≤
      outputCutoff F s := Nat.le_max_right _ _

/-- The finite effective output: enumerate all labelled noncanonical
graphs up to the explicit cutoff. Repeated isomorphism types are harmless. -/
def outputFamily (F : Finset (FiniteGraph 3)) (s : ℕ) : Finset (FiniteGraph (s + 3)) :=
  canonicalFamily F s (outputCutoff F s)

@[simp] theorem mem_outputFamily (F : Finset (FiniteGraph 3)) (s : ℕ)
    (A : FiniteGraph (s + 3)) :
    A ∈ outputFamily F s ↔ A.1 ≤ outputCutoff F s ∧ ¬ Canonical F A.2 :=
  mem_canonicalFamily F s (outputCutoff F s) A

theorem outputFamily_has_edges (F : Finset (FiniteGraph 3))
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty) (s : ℕ)
    {A : FiniteGraph (s + 3)} (hA : A ∈ outputFamily F s) : A.2.edges.Nonempty :=
  canonicalFamily_has_edges F hedges s _ hA

end TuranUniversality.StructuralSuspension
