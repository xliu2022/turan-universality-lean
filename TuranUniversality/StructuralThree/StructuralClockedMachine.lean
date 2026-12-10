module

public import TuranUniversality.Computation.StatePadding
public import TuranUniversality.StructuralThree.StructuralClockedMachineSemantics

/-!
# Fixed finite clocked universal machine and actual-cylinder readback

Padding remains the proved TM0 state padding.  The two position clocks and
Mazoyer colors are real finite fields, independent of the input word.  The
actual product cylinder is projected on its rows before applying genuine
universal-machine soundness.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedMachine

open TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder

set_option synthInstance.maxSize 1024

abbrev State (N : ℕ) := ClockedLocalSystem.State TapeAlphabet (StatePadding.MachineState N)
abbrev terminal (N : ℕ) : State N → Bool := ClockedLocalSystem.terminal
abbrev initial (N : ℕ) : State N → Bool := ClockedLocalSystem.initial
abbrev seed (N : ℕ) : State N → Bool := ClockedLocalSystem.seed

noncomputable def rules (N : ℕ) (β : BinaryWord) :
    List (StructuralWindowCompiler.Rule (Kind (State N) (terminal N))) :=
  StructuralClockedMachineSemantics.tableRules (StatePadding.universalMachine N)
    (tapeInput (encodeWord β))

def addedState (N : ℕ) (i : Fin N) : State N :=
  ⟨.running, .cell .after (.running, (default, some (.inr i))), ⟨.post, .post, .post, .L⟩⟩

theorem addedState_injective (N : ℕ) : Function.Injective (addedState N) := by
  intro i j h
  have hl := congrArg ClockedLocalSystem.State.label h
  simpa only [addedState, LocalSystem.Label.cell.injEq, Prod.mk.injEq,
    Option.some.injEq, Sum.inr.injEq, true_and] using hl

theorem state_card_ge (N : ℕ) : N ≤ Fintype.card (State N) := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (addedState_injective N)

theorem kind_card_ge (N : ℕ) : N ≤ Fintype.card (Kind (State N) (terminal N)) := by
  rw [kind_card]
  have h := state_card_ge N
  omega

theorem exists_padding (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ ε * (Fintype.card (Kind (State N) (terminal N)) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hn : 2 < ε * (N : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hc : (N : ℝ) ≤ Fintype.card (Kind (State N) (terminal N)) := by
    exact_mod_cast kind_card_ge N
  exact ⟨N, hn.le.trans (mul_le_mul_of_nonneg_left hc hε.le)⟩

theorem machine_correct (N : ℕ) (β : BinaryWord) :
    (Turing.TM0.eval (StatePadding.universalMachine N) (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  StatePadding.universal_correct N β

universe u v
variable (N : ℕ) (β : BinaryWord)
  {Roots : Type u} [Fintype Roots] [DecidableEq Roots]
  {Data : Type v} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (State N) (terminal N) → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily (terminal N) (initial N) (seed N)
      P E block (rules N β)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b b₀ b₁ : Data}

/-- The full finite product family reads the actual input into the actual
universal machine.  No injective alphabet projection or semantic certificate
is assumed by this actual-hypergraph theorem. -/
theorem phase_cylinder_wordHalts
    (C : Certificate (terminal N) (initial N) (seed N) P E block H
      (StructuralWindowCompiler.causal_avoidance (terminal N) (initial N) (seed N)
        P E block (rules N β) H hH) S hcover x p c b)
    (W : StructuralPhaseCompletion.Witness (terminal N) (initial N) (seed N)
      E block H S p c b₀ b₁) : WordHalts β := by
  apply (machine_correct N β).mp
  exact StructuralClockedMachineSemantics.phase_cylinder_halts (StatePadding.universalMachine N)
    (tapeInput (encodeWord β)) P E block H hH S hcover C W

end TuranUniversality.StructuralThree.StructuralClockedMachine
