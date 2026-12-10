module

public import TuranUniversality.Computation.StatePadding
public import TuranUniversality.StructuralThree.StructuralUniversalMachine

@[expose] public section

/-! # A genuine universal machine with enough physical types

The padding changes the finite alphabet, not the input or its halting
predicate. The type count can therefore meet the fixed inner-gap condition
before choosing root-block sizes. No increase of the root count is used
to conceal an insufficient number of physical types.
-/

namespace TuranUniversality.StructuralThree.StructuralPaddedMachine

open TuranUniversality.Computation StructuralPhysicalTypes

set_option synthInstance.maxSize 1024

abbrev State (N : ℕ) := CausalLocalSystem.State TapeAlphabet (StatePadding.MachineState N)

abbrev terminal (N : ℕ) : State N → Bool := CausalLocalSystem.terminal
abbrev initial (N : ℕ) : State N → Bool := CausalLocalSystem.initial
abbrev seed (N : ℕ) : State N → Bool := CausalLocalSystem.seed

noncomputable def rules (N : ℕ) (β : BinaryWord) :
    List (StructuralWindowCompiler.Rule (Kind (State N) (terminal N))) :=
  StructuralMachineSemantics.tableRules (StatePadding.universalMachine N) (tapeInput (encodeWord β))

/-- Different added states really yield different cell labels. -/
def addedState (N : ℕ) (i : Fin N) : State N :=
  (.running, .cell .after (.running, (default, some (.inr i))))

theorem addedState_injective (N : ℕ) : Function.Injective (addedState N) := by
  intro i j h
  simpa only [addedState, Prod.mk.injEq, true_and, LocalSystem.Label.cell.injEq,
    Option.some.injEq, Sum.inr.injEq] using h

theorem state_card_ge (N : ℕ) : N ≤ Fintype.card (State N) := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (addedState_injective N)

theorem kind_card_ge (N : ℕ) : N ≤ Fintype.card (Kind (State N) (terminal N)) := by
  rw [kind_card]
  have h := state_card_ge N
  omega

/-- Every positive gap admits an actual finite padding meeting the macro
type-mass threshold. The padding is independent of the binary input. -/
theorem exists_padding (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ ε * (Fintype.card (Kind (State N) (terminal N)) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε)
  have hn : 2 < ε * (N : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hc : (N : ℝ) ≤ Fintype.card (Kind (State N) (terminal N)) := by
    exact_mod_cast kind_card_ge N
  exact ⟨N, hn.le.trans (mul_le_mul_of_nonneg_left hc hε.le)⟩

theorem machine_correct (N : ℕ) (β : BinaryWord) :
    (Turing.TM0.eval (StatePadding.universalMachine N) (tapeInput (encodeWord β))).Dom ↔
      WordHalts β := StatePadding.universal_correct N β

end TuranUniversality.StructuralThree.StructuralPaddedMachine
