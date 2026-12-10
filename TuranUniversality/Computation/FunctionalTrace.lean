module

public import TuranUniversality.Computation.FiniteWindow

/-!
# Exact finite times for partial deterministic trajectories

These elementary lemmas retain the number of actual transitions.  In
particular a terminal state has a unique arrival time, and a directed cycle
of a partial function cannot reach a terminal state.  They will be applied
to concrete bounded tape and verification updates.
-/

@[expose] public section

namespace TuranUniversality.Computation.FunctionalTrace

variable {α β : Type*}

/-- A trace with exactly the displayed number of defined transitions. -/
inductive Run (step : α → Option α) : ℕ → α → α → Prop
  | zero (a : α) : Run step 0 a a
  | succ {n : ℕ} {a b c : α} : step a = some b → Run step n b c → Run step (n + 1) a c

theorem Run.tail {step : α → Option α} {n : ℕ} {a b c : α}
    (h : Run step n a b) (hs : step b = some c) : Run step (n + 1) a c := by
  induction h with
  | zero a => exact .succ hs (.zero c)
  | succ hab _ ih => exact .succ hab (ih hs)

theorem Run.append {step : α → Option α} {n m : ℕ} {a b c : α}
    (h : Run step n a b) (h' : Run step m b c) : Run step (n + m) a c := by
  induction h with
  | zero a => simpa using h'
  | succ hab _ ih => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Run.succ hab (ih h')

theorem Run.reaches {step : α → Option α} {n : ℕ} {a b : α}
    (h : Run step n a b) : StateTransition.Reaches step a b := by
  induction h with
  | zero a => exact .refl
  | succ hab _ ih => exact ih.head hab

theorem Run.of_reaches {step : α → Option α} {a b : α}
    (h : StateTransition.Reaches step a b) : ∃ n, Run step n a b := by
  induction h with
  | refl => exact ⟨0, .zero _⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, hn.tail h⟩

theorem Run.map {step : α → Option α} {step' : β → Option β} (f : α → β)
    (hs : ∀ {a b}, step a = some b → step' (f a) = some (f b))
    {n : ℕ} {a b : α} (h : Run step n a b) : Run step' n (f a) (f b) := by
  induction h with
  | zero a => exact .zero _
  | succ hab _ ih => exact .succ (hs hab) ih

theorem Run.deterministic {step : α → Option α} {n : ℕ} {a b c : α}
    (h : Run step n a b) (h' : Run step n a c) : b = c := by
  induction h generalizing c with
  | zero a => cases h'; rfl
  | succ hab hbc ih =>
    cases h' with
    | succ hab' hbc' =>
      have heq := Option.some.inj (hab.symm.trans hab')
      subst heq
      exact ih hbc'

/-- A deterministic process cannot reach a terminal state at two different
times.  The terminal states themselves are also equal. -/
theorem Run.terminal_unique {step : α → Option α} {n m : ℕ} {a b c : α}
    (h : Run step n a b) (hb : step b = none)
    (h' : Run step m a c) (hc : step c = none) : n = m ∧ b = c := by
  induction h generalizing m c with
  | zero a =>
    cases h' with
    | zero => exact ⟨rfl, rfl⟩
    | succ hs _ => rw [hb] at hs; cases hs
  | succ hab hbc ih =>
    cases h' with
    | zero => rw [hc] at hab; cases hab
    | succ hab' hbc' =>
      have heq := Option.some.inj (hab.symm.trans hab')
      subst heq
      obtain ⟨ht, hs⟩ := ih hb hbc' hc
      exact ⟨congrArg (· + 1) ht, hs⟩

theorem eval_dom_iff (step : α → Option α) (a : α) :
    (StateTransition.eval step a).Dom ↔ ∃ n b, Run step n a b ∧ step b = none := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp h
    obtain ⟨hr, ht⟩ := StateTransition.mem_eval.mp hb
    obtain ⟨n, hn⟩ := Run.of_reaches hr
    exact ⟨n, b, hn, ht⟩
  · rintro ⟨n, b, hr, ht⟩
    exact Part.dom_iff_mem.mpr ⟨b, StateTransition.mem_eval.mpr ⟨hr.reaches, ht⟩⟩

/-- Property R1 for every partial deterministic update, including states that
were not reached from an initialization. -/
theorem no_cycle_to_terminal {step : α → Option α} {a z : α} {n m : ℕ}
    (hn : 0 < n) (hcycle : Run step n a a) (hpath : Run step m a z)
    (hz : step z = none) : False := by
  have ht := (hcycle.append hpath).terminal_unique hz hpath hz
  omega

end TuranUniversality.Computation.FunctionalTrace
