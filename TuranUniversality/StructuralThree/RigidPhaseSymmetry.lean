module

public import TuranUniversality.StructuralThree.RigidScalarConstruction
public import TuranUniversality.StructuralThree.RootBlockSymmetry

@[expose] public section

/-! # The actual J/F root-block interchange

The two phase blocks have equal sizes. This explicit root permutation
preserves the block-constant macro score, without being assumed to preserve
the rigid matching codes themselves.
-/

namespace TuranUniversality.StructuralThree.RigidPhaseSymmetry

open Weighted StructuralPhysicalTypes RigidScalarConstruction

universe u

def moduleSwap : Fin 7 ≃ Fin 7 := Equiv.swap 4 5

def blockSwap : Fin 8 ≃ Fin 8 := Equiv.swap 5 6

theorem half_swap (n N : ℕ) (b : Fin 8) : half n N (blockSwap b) = half n N b := by
  fin_cases b <;> rfl

def rootSwap (n N : ℕ) : Roots n N ≃ Roots n N :=
  Equiv.sigmaCongr blockSwap (fun b =>
    Equiv.cast (congrArg (fun k => Fin k ⊕ Fin k) (half_swap n N b).symm))

@[simp] theorem rootSwap_fst (n N : ℕ) (r : Roots n N) :
    (rootSwap n N r).fst = blockSwap r.fst := rfl

theorem block_swap (n N : ℕ) (r : Roots n N) :
    block n N (rootSwap n N r) = Option.map moduleSwap (block n N r) := by
  unfold block
  rw [rootSwap_fst]
  have h (b : Fin 8) : blockIndex.symm (blockSwap b) = Option.map moduleSwap (blockIndex.symm b) := by
    fin_cases b <;> rfl
  exact h r.fst

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {n N : ℕ} (C : IndexedCodes terminal n N) (hC : Inside terminal C)

theorem scalar_block_swap (r : Roots n N) :
    (scalar terminal initial seed C hC).rootBlock (rootSwap n N r) =
      Option.map moduleSwap ((scalar terminal initial seed C hC).rootBlock r) := block_swap n N r

theorem scalar_modules_swap (e : Fin 7) :
    (scalar terminal initial seed C hC).modules (moduleSwap e) =
      (scalar terminal initial seed C hC).modules e := by
  change modules terminal initial seed (moduleSwap e) = modules terminal initial seed e
  fin_cases e <;> simp [moduleSwap, Equiv.swap_apply_def, modules]

theorem phi_swap (z : Roots n N → ℝ) (y : Kind State terminal → ℝ)
    (hz : (scalar terminal initial seed C hC).BlockConstant z)
    (hp : rootMass z + typeMass y = 1) :
    (scalar terminal initial seed C hC).phi (z ∘ rootSwap n N) y =
      (scalar terminal initial seed C hC).phi z y :=
  (scalar terminal initial seed C hC).phi_reindex (rootSwap n N) moduleSwap
    (scalar_block_swap terminal initial seed C hC) z y hz hp
    (scalar_modules_swap terminal initial seed C hC)

end TuranUniversality.StructuralThree.RigidPhaseSymmetry
