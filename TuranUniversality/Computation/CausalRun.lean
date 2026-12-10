module

public import TuranUniversality.Computation.RowInput

/-!
# Finite causal runs of the proved ordinary machine interpreter

The reset alphabet already certifies a unique genuinely halting head using
finite unary and adjacent-pair tests.  Here its reset row is a terminal row:
every transition leaving such a row is deleted.  A finite initial-to-terminal
path is equivalent to actual ordinary-machine halting.  In particular, a head
lost at a finite boundary cannot supply a terminal certificate.

This is a causal finite-interval machine semantics, with free blank padding.
It does not yet select a canonical width or establish the no-cycle-to-terminal
property on arbitrary wall-free cyclic rows.
-/

@[expose] public section

namespace TuranUniversality.Computation.CausalRun

open Turing Cellular ResetGrammar ResetProtocol

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- The only source phases with a successor.  The three reset decorations
now constitute the terminal phase and have no outgoing transitions. -/
def Active (s : Symbol Γ Λ) : Prop := s.1 = .initial ∨ s.1 = .running

/-- A concrete radius-one table, obtained by deleting transitions out of
terminal decorations from the proved machine simulation. -/
def LocalStep (M : TM0.Machine Γ Λ) (frozen : Cell Γ Λ)
    (l a r b : Symbol Γ Λ) : Prop :=
  Active a ∧ ResetProtocol.LocalStep M frozen l a r b

/-- Every interior position checks the actual local table, including the
fixed blank exterior at both endpoints. -/
def Step {n : ℕ} (M : TM0.Machine Γ Λ) (frozen : FiniteRow n Γ Λ)
    (s t : Segment n Γ Λ) : Prop :=
  Admissible M s ∧ Admissible M t ∧ ∀ i : Fin n,
    LocalStep M (frozen i) (extendSymbol s (i - 1)) (s i)
      (extendSymbol s (i + 1)) (t i)

theorem step_to_resetStep {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) {s t : Segment n Γ Λ}
    (h : Step M frozen s t) : ResetProtocol.Step M frozen s t :=
  ⟨h.1, h.2.1, fun i => (h.2.2 i).2⟩

theorem step_iff {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) (s t : Segment n Γ Λ) :
    Step M frozen s t ↔ ResetProtocol.Step M frozen s t ∧ ∀ i, Active (s i) := by
  constructor
  · intro h
    exact ⟨step_to_resetStep M frozen h, fun i => (h.2.2 i).1⟩
  · rintro ⟨h, ha⟩
    exact ⟨h.1, h.2.1, fun i => ⟨ha i, h.2.2 i⟩⟩

theorem step_initial {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) (hn : 0 < n) :
    Step M frozen (initialRow n) (runningRow frozen) := by
  apply (step_iff M frozen _ _).mpr
  exact ⟨ResetProtocol.step_initial M frozen hn, fun _ => Or.inl rfl⟩

/-- One complete running transition is exactly the proved synchronous
machine update, with no semantic correctness premise. -/
theorem step_from_running {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen r : FiniteRow n Γ Λ) {s : Segment n Γ Λ}
    (h : Step M frozen (runningRow r) s) :
    (∀ i, (s i).1 ≠ .initial) ∧ data s = finiteUpdate M r :=
  ResetProtocol.step_from_running M frozen r (step_to_resetStep M frozen h)

theorem step_running {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen r : FiniteRow n Γ Λ) (hn : 0 < n) :
    Step M frozen (runningRow r) (runningRow (finiteUpdate M r)) := by
  apply (step_iff M frozen _ _).mpr
  exact ⟨ResetProtocol.step_running M frozen r hn, fun _ => Or.inr rfl⟩

theorem terminal_no_successor {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) {s t : Segment n Γ Λ}
    (hs : IsReset s) : ¬ Step M frozen s t := by
  intro h
  obtain ⟨a, b, htags⟩ := hs
  have hmem : Tag.halt ∈ tags s := by rw [htags]; simp
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
  have ha := (h.2.2 i).1
  simp only [Active, hi] at ha
  simp at ha

/-- Acceptance is a positive finite path to a locally certified terminal
row, not a return to the initial row and not boundary exhaustion. -/
def Accepts {n : ℕ} (M : TM0.Machine Γ Λ) (frozen : FiniteRow n Γ Λ) : Prop :=
  ∃ s : Segment n Γ Λ, IsReset s ∧
    Relation.TransGen (Step M frozen) (initialRow n) s

/-- Every accepting causal history contains a genuine halting instruction
along the actual finite machine trajectory. -/
theorem accepts_sound {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) (hn : 0 < n) (h : Accepts M frozen) :
    EventuallyHalts M frozen := by
  obtain ⟨s, hs, hp⟩ := h
  have hreset : Relation.TransGen (ResetProtocol.Step M frozen) (initialRow n) s :=
    Relation.TransGen.mono (fun _ _ h => step_to_resetStep M frozen h) _ _ hp
  rcases positive_reach_invariant M frozen hn hreset with hh | ⟨t, ht⟩
  · exact hh
  · have htag := reset_tags hs ⟨0, hn⟩
    simp only [ht, runningRow] at htag
    simp at htag

theorem running_iterations {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) (hn : 0 < n) (t : ℕ) :
    Relation.ReflTransGen (Step M frozen) (runningRow frozen)
      (runningRow ((finiteUpdate M)^[t] frozen)) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (step_running M frozen _ hn)

/-- A reached single halting head supplies the finite horizontal terminal
certificate; the history stops there and has no reset transition. -/
theorem accepts_of_unique_halting {n : ℕ} (M : TM0.Machine Γ Λ)
    (frozen : FiniteRow n Γ Λ) (hn : 0 < n) (t : ℕ)
    (h : UniqueHaltingHead M ((finiteUpdate M)^[t] frozen)) : Accepts M frozen := by
  have hfix := finiteUpdate_fixed_of_terminal M _ (uniqueHaltingHead_allTerminal M h)
  obtain ⟨j, q, hq, hm, hother⟩ := h
  let d := decorate j ((finiteUpdate M)^[t] frozen)
  have ha : Admissible M d := decorate_admissible M _ j q hq hm hother
  have hr : IsReset d := decorate_reset j _
  have hstep : Step M frozen (runningRow ((finiteUpdate M)^[t] frozen)) d := by
    apply (step_iff M frozen _ _).mpr
    exact ⟨step_to_reset M frozen _ hn ha hr hfix.symm, fun _ => Or.inr rfl⟩
  exact ⟨d, hr, (Relation.TransGen.head' (step_initial M frozen hn)
    (running_iterations M frozen hn t)).tail hstep⟩

/-- An actual initial tape word halts exactly when some finite padded
interval admits the concrete initial-to-terminal local computation. -/
theorem halts_iff_accepts (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔ ∃ k : ℕ, Accepts M (inputFrozen (Λ := Λ) k input) := by
  constructor
  · intro hh
    obtain ⟨k, w, hreach, ht⟩ := (WindowConfig.halts_iff_finite_window M input).mp hh
    obtain ⟨t, hiter⟩ := bounded_iterate_of_reaches M hreach
    have hext : extend ((finiteUpdate M)^[t] (inputFrozen (Λ := Λ) k input)) = windowRow w := by
      rw [extend_finite_iterate, inputFrozen,
        extend_restrict (windowRow_supported (WindowConfig.initial k input))]
      exact hiter
    exact ⟨k, accepts_of_unique_halting M _ (WindowConfig.width_pos _) t
      (uniqueHaltingHead_of_window M w (WindowConfig.width_reaches M hreach) hext ht)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := accepts_sound M _ (WindowConfig.width_pos _) hk
    exact (halts_iff_finite_cellular M input).mpr ⟨k, t, ht⟩

/-- The terminal causal semantics also reads the exact static local input
constraints, allowing arbitrary left and right blank padding. -/
theorem finite_valid_accepts_halts {n : ℕ} (M : TM0.Machine Γ Λ) (input : List Γ)
    (s : Fin n → StaticInput.Symbol Γ) (hv : StaticInput.Valid input (List.ofFn s))
    (h : Accepts M (fun i => StaticInput.frozen (Λ := Λ) (s i))) :
    (TM0.eval M input).Dom := by
  obtain ⟨last, hlast, hpath⟩ := h
  have hn : 0 < n := by
    obtain ⟨a, b, heq⟩ := hlast
    have hlen := congrArg List.length heq
    simp only [tags, List.length_ofFn, List.length_append, List.length_replicate,
      List.length_cons] at hlen
    omega
  have hreset : Relation.TransGen
      (ResetProtocol.Step M (fun i => StaticInput.frozen (Λ := Λ) (s i))) (initialRow n) last :=
    Relation.TransGen.mono (fun _ _ h => step_to_resetStep M _ h) _ _ hpath
  have hadm : Admissible M last := by
    induction hpath with
    | single hstep => exact hstep.2.1
    | tail _ hstep _ => exact hstep.2.1
  exact StaticInput.finite_valid_return_halts M input s hv
    (hreset.tail (step_reset M _ hn hadm hlast))

/-- A single fixed finite ordinary interpreter now has a proved causal
initial-to-terminal interpretation of the literal binary-word predicate. -/
theorem exists_finite_causal_interpreter :
    ∃ (c : ToPartrec.Code)
      (initial : Inhabited {q // q ∈ tapeStateSupport c})
      (M : @TM0.Machine TapeAlphabet {q // q ∈ tapeStateSupport c} initial),
      ∀ β : BinaryWord,
        WordHalts β ↔ ∃ k : ℕ,
          @Accepts TapeAlphabet {q // q ∈ tapeStateSupport c} inferInstance initial
            _ M (@inputFrozen TapeAlphabet {q // q ∈ tapeStateSupport c} inferInstance
              initial k (tapeInput (encodeWord β))) := by
  obtain ⟨c, initial, M, hM⟩ := exists_finite_word_tapeMachine
  let _ := initial
  exact ⟨c, initial, M, fun β => (hM β).symm.trans
    (halts_iff_accepts M (tapeInput (encodeWord β)))⟩

end TuranUniversality.Computation.CausalRun
