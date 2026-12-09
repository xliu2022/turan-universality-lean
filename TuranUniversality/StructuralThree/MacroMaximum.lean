module

public import TuranUniversality.StructuralThree.ReferenceTrial

@[expose] public section

/-! # The attained maximum of the actual macro polynomial

The maximum is chosen from the compact-simplex existence theorem already
proved for `jointPhi`. Its probability constraint and maximality are proved
properties of that choice. The reference estimates then give explicit
lower bounds for this actual maximum.
-/

namespace TuranUniversality.StructuralThree

open Weighted

namespace ScalarData

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- An actual maximizing probability weighting, chosen from the proved
existence theorem on the finite joint simplex. -/
noncomputable def maximumWeights (S : ScalarData Roots Kinds Modules) :
    Roots ⊕ Kinds → ℝ := Classical.choose S.exists_phi_maximizer

noncomputable def macroMaximum (S : ScalarData Roots Kinds Modules) : ℝ :=
  S.jointPhi S.maximumWeights

theorem maximumWeights_probability (S : ScalarData Roots Kinds Modules) :
    ProbabilityWeights S.maximumWeights :=
  (Classical.choose_spec S.exists_phi_maximizer).1

theorem jointPhi_le_macroMaximum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : ProbabilityWeights p) :
    S.jointPhi p ≤ S.macroMaximum :=
  (Classical.choose_spec S.exists_phi_maximizer).2 p hp

theorem macroMaximum_attained (S : ScalarData Roots Kinds Modules) :
    ∃ p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧ S.jointPhi p = S.macroMaximum :=
  ⟨S.maximumWeights, S.maximumWeights_probability, rfl⟩

/-- All actual maximizing probability points have the same value. -/
theorem jointPhi_eq_macroMaximum_of_maximizer (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : ProbabilityWeights p)
    (hmax : ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' →
      S.jointPhi p' ≤ S.jointPhi p) : S.jointPhi p = S.macroMaximum := by
  exact le_antisymm (S.jointPhi_le_macroMaximum p hp)
    (hmax S.maximumWeights S.maximumWeights_probability)

theorem reference_le_macroMaximum (S : ScalarData Roots Kinds Modules)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots) :
    S.phi S.referenceRoots S.referenceTypes ≤ S.macroMaximum :=
  S.jointPhi_le_macroMaximum S.referenceWeights (S.reference_probabilityWeights hq hmq)

theorem macroMaximum_reference_lower (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hq : 0 < Fintype.card Roots) (hmq : Fintype.card Kinds ≤ Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2) -
      (referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L : ℝ) /
        (Fintype.card Roots : ℝ) ^ 3 ≤ S.macroMaximum :=
  (S.reference_lower L hq hmq hL).trans (S.reference_le_macroMaximum hq hmq)

theorem macroMaximum_reference_improvement (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) :
    coeffA (Fintype.card Roots) +
      (Fintype.card Kinds : ℝ) / (16 * (Fintype.card Roots : ℝ) ^ 2) ≤ S.macroMaximum :=
  S.reference_improvement_le_jointPhi_maximizer L S.maximumWeights hm hlarge hL
    S.jointPhi_le_macroMaximum

theorem coeffA_lt_macroMaximum (S : ScalarData Roots Kinds Modules) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L) : coeffA (Fintype.card Roots) < S.macroMaximum :=
  S.coeffA_lt_jointPhi_maximizer L S.maximumWeights hm hlarge hL S.jointPhi_le_macroMaximum

end ScalarData

end TuranUniversality.StructuralThree
