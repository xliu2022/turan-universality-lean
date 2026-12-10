module

public import TuranUniversality.StructuralThree.RigidBlockCodeSizes
public import TuranUniversality.StructuralThree.ReservedKindIndex
public import TuranUniversality.StructuralThree.StructuralBlockParameters

@[expose] public section

/-! # Rigid root codes with the actual structural module labels

The baseline block and seven equal module blocks have exactly prescribed
sizes. Kinds are assigned the constructed disjoint perfect matchings;
the three-code rigidity remains a theorem about these actual matchings.
-/

namespace TuranUniversality.StructuralThree.RigidScalarConstruction

open scoped BigOperators
open Weighted StructuralPhysicalTypes

def blockIndex : Option Module ≃ Fin 8 where
  toFun := fun b => match b with | none => 0 | some e => e.succ
  invFun := Fin.cases none some
  left_inv := by intro b; cases b <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def half (n N : ℕ) (b : Fin 8) : ℕ :=
  match blockIndex.symm b with | none => N | some _ => n

abbrev Roots (n N : ℕ) := DisjointCycleBlocks.BlockRoots (half n N)

def block (n N : ℕ) (r : Roots n N) : Option Module := blockIndex.symm r.fst

theorem half_index (n N : ℕ) (b : Option Module) :
    half n N (blockIndex b) = match b with | none => N | some _ => n := by
  unfold half
  rw [Equiv.symm_apply_apply]

theorem roots_card (n N : ℕ) : Fintype.card (Roots n N) = 2*(N+7*n) := by
  rw [RigidBlockCodeSizes.total_card, ← Equiv.sum_comp blockIndex (half n N)]
  simp [half_index, StructuralPhysicalTypes.Module]

theorem fiber_card (n N : ℕ) (b : Option Module) :
    (Finset.univ.filter fun r : Roots n N => block n N r = b).card =
      2*(match b with | none => N | some _ => n) := by
  have heq : (Finset.univ.filter fun r : Roots n N => block n N r = b) =
      (Finset.univ.filter fun r : Roots n N => r.fst = blockIndex b) := by
    apply Finset.filter_congr
    intro r _
    change blockIndex.symm r.fst = b ↔ r.fst = blockIndex b
    exact blockIndex.symm_apply_eq
  rw [heq, RigidBlockCodeSizes.block_card, half_index]

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

abbrev IndexedCodes (n N : ℕ) := CodeSystem (Roots n N) (Fin (Fintype.card (Kind State terminal)))

def Inside {n N : ℕ} (C : IndexedCodes terminal n N) : Prop :=
  ∀ i p, p ∈ (C.missing i).pairs → ∀ a ∈ p, ∀ b ∈ p, a.fst = b.fst

noncomputable def codes {n N : ℕ} (C : IndexedCodes terminal n N) :
    CodeSystem (Roots n N) (Kind State terminal) where
  missing A := C.missing (ReservedKindIndex.index terminal A)
  disjoint A B hAB := C.disjoint (ReservedKindIndex.index terminal A) (ReservedKindIndex.index terminal B) (fun h => hAB ((ReservedKindIndex.index terminal).injective h))

noncomputable def scalar {n N : ℕ} (C : IndexedCodes terminal n N) (hC : Inside terminal C) :
    ScalarData (Roots n N) (Kind State terminal) Module where
  codes := codes terminal C
  rootBlock := block n N
  modules := modules terminal initial seed
  missing_block A p hp a ha b hb :=
    congrArg blockIndex.symm (hC (ReservedKindIndex.index terminal A) p hp a ha b hb)

theorem scalar_modules {n N : ℕ} (C : IndexedCodes terminal n N) (hC : Inside terminal C)
    (e : Module) : (scalar terminal initial seed C hC).modules e =
      modules terminal initial seed e := rfl

theorem rootFiber_card {n N : ℕ} (C : IndexedCodes terminal n N) (hC : Inside terminal C)
    (b : Option Module) : ((scalar terminal initial seed C hC).rootFiber b).card =
      2*(match b with | none => N | some _ => n) := fiber_card n N b

theorem moduleRoots_card {n N : ℕ} (C : IndexedCodes terminal n N) (hC : Inside terminal C)
    (e : Module) : ((scalar terminal initial seed C hC).moduleRoots e).card = 2*n :=
  fiber_card n N (some e)

omit [DecidableEq State] in
/-- The finite rigid catalogue is constructed at every sufficiently large
pair of block sizes; all kinds are actual physical kinds. -/
theorem exists_codes (n N : ℕ)
    (hn : 8*Fintype.card (Kind State terminal)+32 ≤ n)
    (hN : 8*Fintype.card (Kind State terminal)+32 ≤ N) :
    ∃ C : IndexedCodes terminal n N, Inside terminal C ∧
      RigidBlockCodes.ThreeCodeRigid (kind_card_ge_three terminal) C := by
  have hm := kind_card_ge_three terminal
  obtain ⟨C, hC, hr, _⟩ := RigidBlockCodes.exists_rigid_block_codes 8
    (Fintype.card (Kind State terminal)) (half n N) (by decide) hm
    (by
      intro b
      unfold half
      cases blockIndex.symm b <;> dsimp <;> omega)
    (by
      intro b
      unfold half
      cases blockIndex.symm b <;> dsimp <;> omega)
  exact ⟨C, hC, hr⟩

end TuranUniversality.StructuralThree.RigidScalarConstruction
