module

public import TuranUniversality.StructuralThree.RigidScalarConstruction

@[expose] public section

/-! # The three distinguished physical codes pin every actual root

The frame uses the payload, phase and neutral codes themselves. Their
indices are proved to be the three rigid catalogue indices.
-/

namespace TuranUniversality.StructuralThree.RigidScalarConstruction

open Weighted StructuralPhysicalTypes

universe u
variable {State : Type u} [Fintype State]
  (terminal : State → Bool) {n N : ℕ} (C : IndexedCodes terminal n N)

theorem codePairs_eq (A : Kind State terminal) :
    codePairs (codes terminal C) A = (C.missing (ReservedKindIndex.index terminal A)).code := rfl

/-- Even allowing each of the three image codes to be any physical code,
the only possible root permutation is the identity. -/
theorem three_physical_codes_rigid
    (hr : RigidBlockCodes.ThreeCodeRigid (kind_card_ge_three terminal) C)
    (f : Roots n N ≃ Roots n N)
    (hP : ∃ A, (codePairs (codes terminal C) (payload terminal)).image (fun p => p.image f) =
      codePairs (codes terminal C) A)
    (hB : ∃ A, (codePairs (codes terminal C) (phase terminal)).image (fun p => p.image f) =
      codePairs (codes terminal C) A)
    (hN : ∃ A, (codePairs (codes terminal C) (neutral terminal)).image (fun p => p.image f) =
      codePairs (codes terminal C) A) : f = Equiv.refl _ := by
  apply hr f
  · obtain ⟨A, hA⟩ := hP
    refine ⟨ReservedKindIndex.index terminal A, ?_⟩
    simpa only [codePairs_eq, ReservedKindIndex.index_payload] using hA
  · obtain ⟨A, hA⟩ := hB
    refine ⟨ReservedKindIndex.index terminal A, ?_⟩
    simpa only [codePairs_eq, ReservedKindIndex.index_phase] using hA
  · obtain ⟨A, hA⟩ := hN
    refine ⟨ReservedKindIndex.index terminal A, ?_⟩
    simpa only [codePairs_eq, ReservedKindIndex.index_neutral] using hA

end TuranUniversality.StructuralThree.RigidScalarConstruction
