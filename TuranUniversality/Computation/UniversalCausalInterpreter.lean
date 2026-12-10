module

public import TuranUniversality.Computation.CausalLocalSystem

/-!
# One fixed finite machine for the actual binary-word halting predicate

These fixed witnesses are selected from the already proved finite-machine
interpreter theorem.  Their correctness is a theorem, not a field supplied
by a later tableau or hypergraph construction.  Selecting the witnesses is
noncomputable here; encoded primitive-recursive table compilation remains a
separate obligation.
-/

@[expose] public section

namespace TuranUniversality.Computation.UniversalCausalInterpreter

open Turing

noncomputable def code : ToPartrec.Code := Classical.choose exists_finite_word_tapeMachine

abbrev MachineState := {q // q ∈ tapeStateSupport code}

theorem code_spec :
    ∃ (initial : Inhabited MachineState)
      (M : @TM0.Machine TapeAlphabet MachineState initial),
      ∀ β : BinaryWord,
        (@TM0.eval TapeAlphabet MachineState initial inferInstance
          M (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  Classical.choose_spec exists_finite_word_tapeMachine

noncomputable instance machineStateInhabited : Inhabited MachineState :=
  Classical.choose code_spec

noncomputable instance machineStateFintype : Fintype MachineState := by
  classical
  exact inferInstanceAs (Fintype ↥(tapeStateSupport code))

noncomputable instance machineStateDecidableEq : DecidableEq MachineState := Classical.decEq _

noncomputable instance tapeAlphabetDecidableEq : DecidableEq TapeAlphabet := Classical.decEq _

theorem machine_spec :
    ∃ M : TM0.Machine TapeAlphabet MachineState,
      ∀ β : BinaryWord, (TM0.eval M (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  Classical.choose_spec code_spec

noncomputable def machine : TM0.Machine TapeAlphabet MachineState :=
  Classical.choose machine_spec

theorem machine_correct (β : BinaryWord) :
    (TM0.eval machine (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  Classical.choose_spec machine_spec β

theorem wordHalts_iff_accepts (β : BinaryWord) :
    WordHalts β ↔ ∃ k : ℕ,
      CausalRun.Accepts machine (ResetProtocol.inputFrozen k (tapeInput (encodeWord β))) :=
  (machine_correct β).symm.trans (CausalRun.halts_iff_accepts machine _)

/-- Actual finite wall-frame transition and prefix checks for this fixed
interpreter certify the literal WordHalts predicate. -/
theorem trace_wordHalts (β : BinaryWord) {n T : ℕ} (hT : 0 < T)
    (rows : Fin (T + 1) → CausalLocalSystem.Frame machine n)
    (h0 : (rows 0).phase = .initial) (hTlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, ∀ i : Fin n,
      CausalLocalSystem.Evolution machine ((rows t.castSucc).label (LocalSystem.leftIndex i))
        ((rows t.castSucc).label (LocalSystem.centerIndex i))
        ((rows t.castSucc).label (LocalSystem.rightIndex i))
        ((rows t.succ).label (LocalSystem.centerIndex i)))
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).2 →
      ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols (tapeInput (encodeWord β))).length →
        LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).2 =
          (CausalLocalSystem.inputSymbols (tapeInput (encodeWord β)))[j]?) :
    WordHalts β :=
  (machine_correct β).mp
    (CausalLocalSystem.trace_halts machine _ hT rows h0 hTlast hstep hprefix)

end TuranUniversality.Computation.UniversalCausalInterpreter
