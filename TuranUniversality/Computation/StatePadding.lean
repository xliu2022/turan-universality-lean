module

public import TuranUniversality.Computation.UniversalCausalInterpreter

@[expose] public section

/-! # Arbitrarily large finite machine state alphabets

The original state space embeds into a disjoint sum. Every reachable
transition stays in that image, so the additional states do not change
the computation on any input. This supplies genuine finite alphabet
padding, independently of the number of roots in the outer graph.
-/

namespace TuranUniversality.Computation.StatePadding

open Turing

universe u v
variable {Γ : Type u} {Q : Type v} [Inhabited Γ] [Inhabited Q]

instance paddedInhabited (N : ℕ) : Inhabited (Q ⊕ Fin N) := ⟨Sum.inl default⟩

def alphabetIdentity : PointedMap Γ Γ := ⟨id, rfl⟩

def inclusion (N : ℕ) : PointedMap Q (Q ⊕ Fin N) := ⟨Sum.inl, rfl⟩

def retraction (N : ℕ) : Q ⊕ Fin N → Q := Sum.elim id (fun _ => default)

/-- A literal finite transition table extension. From an original state,
the new table always returns an original state. -/
def machine (M : TM0.Machine Γ Q) (N : ℕ) : TM0.Machine Γ (Q ⊕ Fin N) :=
  M.map alphabetIdentity alphabetIdentity (inclusion N) (retraction N)

@[simp] theorem retraction_inclusion (N : ℕ) (q : Q) :
    retraction N (inclusion N q) = q := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Padding preserves halting on every input, in both directions. -/
theorem eval_dom_iff (M : TM0.Machine Γ Q) (N : ℕ) (input : List Γ) :
    (TM0.eval (machine M N) input).Dom ↔ (TM0.eval M input).Dom := by
  have hi : (TM0.init input : TM0.Cfg Γ Q).map alphabetIdentity (inclusion N) =
      (TM0.init input : TM0.Cfg Γ (Q ⊕ Fin N)) := by
    simpa [alphabetIdentity] using TM0.map_init alphabetIdentity (inclusion N) input
  have hs := M.map_respects alphabetIdentity alphabetIdentity (inclusion N) (retraction N)
    (TM0.univ_supports M) (fun _ => rfl) (fun _ _ => rfl)
  exact StateTransition.tr_eval_dom hs ⟨Set.mem_univ _, hi⟩

/-- The original states are a proved closed support of the extended table.
The additional states cannot be entered from the initial configuration. -/
theorem supports_original (M : TM0.Machine Γ Q) (N : ℕ) :
    TM0.Supports (machine M N) (Set.range (Sum.inl : Q → Q ⊕ Fin N)) := by
  constructor
  · exact ⟨default, rfl⟩
  · intro q a q' stmt hs hq
    obtain ⟨q, rfl⟩ := hq
    change (M q a).map (Prod.map (inclusion N) (TM0.Stmt.map alphabetIdentity)) =
      some (q', stmt) at hs
    obtain ⟨s, _, he⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨s.1, congrArg Prod.fst he⟩

section Universal

abbrev MachineState (N : ℕ) := UniversalCausalInterpreter.MachineState ⊕ Fin N

noncomputable def universalMachine (N : ℕ) : TM0.Machine TapeAlphabet (MachineState N) :=
  machine UniversalCausalInterpreter.machine N

/-- The finite universal interpreter may have arbitrarily many additional
states without changing the literal WordHalts predicate. -/
theorem universal_correct (N : ℕ) (β : BinaryWord) :
    (TM0.eval (universalMachine N) (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  (eval_dom_iff UniversalCausalInterpreter.machine N _).trans
    (UniversalCausalInterpreter.machine_correct β)

theorem machineState_card (N : ℕ) :
    Fintype.card (MachineState N) = Fintype.card UniversalCausalInterpreter.MachineState + N := by
  simp only [MachineState, Fintype.card_sum, Fintype.card_fin]

end Universal

end TuranUniversality.Computation.StatePadding
