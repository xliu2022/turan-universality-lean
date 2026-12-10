module

public import TuranUniversality.Computation.ClockedCanonicalUnique
public import TuranUniversality.Computation.ClockedPrefixCompleteness

/-!
# The unique genuine finite accepting history

The record contains actual finite product states and checks of the
literal transition grammar.  Its existence is proved from real machine
halting and its uniqueness is proved from the two clocks, deterministic
machine evolution, and the fully proved Mazoyer synchronizer.  Neither
machine correctness nor canonical dimensions is an input field.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- A literal finite accepting product history, with its own dimensions. -/
structure AcceptingHistory (M : TM0.Machine Γ Λ) (input : List Γ) where
  interior : ℕ
  height : ℕ
  rows : Fin (height + 1) → Frame M interior
  initial : (rows 0).phase = .initial
  terminal : (rows (Fin.last height)).phase = .terminal
  steps : ∀ t : Fin height, (rows t.castSucc).FullStep (rows t.succ)
  input_valid : StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static)

namespace AcceptingHistory
variable {M : TM0.Machine Γ Λ} {input : List Γ}

/-- The whole accepting history is unique, even when its dimensions are
not fixed in advance. -/
theorem unique (A B : AcceptingHistory M input) : A = B := by
  rcases A with ⟨n, H, rows, h0, ht, hs, hv⟩
  rcases B with ⟨n', H', rows', h0', ht', hs', hv'⟩
  obtain ⟨hn, hH, hr⟩ := canonical_trace_unique M input rows rows'
    h0 ht hs hv h0' ht' hs' hv'
  cases hn
  cases hH
  have hr' : rows = rows' := eq_of_heq hr
  cases hr'
  rfl

instance : Subsingleton (AcceptingHistory M input) := ⟨unique⟩

theorem height_pos (A : AcceptingHistory M input) : 0 < A.height := by
  by_contra hn
  have hh : Fin.last A.height = (0 : Fin (A.height + 1)) := Fin.ext (show A.height = 0 by omega)
  have ht := A.terminal
  rw [hh, A.initial] at ht
  cases ht

theorem halts (A : AcceptingHistory M input) : (TM0.eval M input).Dom := by
  apply trace_halts M input A.height_pos A.rows A.initial A.terminal
  · intro t i
    simpa only [LocalSystem.rotate_symm_center, LocalSystem.rotate_center] using
      A.steps t (LocalSystem.centerIndex i)
  · exact (A.rows 0).prefix_of_valid input A.input_valid

theorem canonical_data (A : AcceptingHistory M input) :
    ∃ k z, FunctionalTrace.Run (TM0.step M) k (TM0.init input) z ∧ TM0.step M z = none ∧
      A.interior = 2 * (k + 1) + input.length ∧
      A.height = k + 2 + 2 * (A.interior + 1) := by
  obtain ⟨k, z, hr, hz, _, _, hw, hh⟩ := trace_canonical_data M input A.rows
    A.initial A.terminal A.steps A.input_valid
  exact ⟨k, z, hr, hz, hw, hh⟩

theorem width_le_height (A : AcceptingHistory M input) : A.interior + 2 ≤ A.height :=
  trace_height_ge_width M A.rows A.initial A.terminal A.steps

end AcceptingHistory

/-- Real halting constructs an actual finite history; uniqueness is a
theorem about the literal finite grammar. -/
theorem exists_unique_accepting_history (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom) :
    ∃! _A : AcceptingHistory M input, True := by
  obtain ⟨n, H, _, rows, h0, ht, hs, hv, _⟩ := exists_full_trace_of_halts M input hinput hhalts
  exact ⟨⟨n, H, rows, h0, ht, hs, hv⟩, trivial, fun B _ => AcceptingHistory.unique B _⟩

theorem nonempty_accepting_history_iff (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) : Nonempty (AcceptingHistory M input) ↔ (TM0.eval M input).Dom := by
  constructor
  · rintro ⟨A⟩
    exact A.halts
  · intro hh
    obtain ⟨A, _, _⟩ := exists_unique_accepting_history M input hinput hh
    exact ⟨A⟩

/-- The fixed primitive history used to name the two physical phase
cores.  This choice is made only after genuine existence and uniqueness
have been proved. -/
noncomputable def canonicalHistory (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom) : AcceptingHistory M input :=
  Classical.choice ((nonempty_accepting_history_iff M input hinput).mpr hhalts)

theorem accepting_history_eq_canonical (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom) (A : AcceptingHistory M input) :
    A = canonicalHistory M input hinput hhalts := AcceptingHistory.unique _ _

end TuranUniversality.Computation.ClockedLocalSystem
