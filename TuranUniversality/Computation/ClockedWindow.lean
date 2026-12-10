module

public import TuranUniversality.Computation.FunctionalTrace
public import TuranUniversality.Computation.BoundedCellular
public import TuranUniversality.Computation.UniversalCausalInterpreter

/-!
# Canonical two-clock windows for an ordinary two-sided machine

The actual finite-window machine is augmented by two outward-moving clocks.
The displayed natural numbers are their remaining distances to the two walls;
this file proves the row-level semantics of those distances.  It does not
claim that these numbers are a finite cell alphabet.  Their finite local
position-track realization is a separate step.

The left clock starts one blank cell before the input Start; the right clock
starts at the blank delimiter after the input.  Verification entry requires
an actual halting work instruction and zero remaining distance on both
clocks.  Consequently the left static padding has length `T+1`, the right
static After padding has length `T`, and the finite tape buffers have exactly
`T+1` blanks on each side, where `T` is the genuine first halting time.

This symmetric construction reuses the already verified two-sided TM0
interpreter.  Its canonical width is `2*(T+1)+input.length` for nonempty input.
It avoids assuming an unproved one-sided-machine normalization.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedWindow

open Turing FunctionalTrace

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

structure State (Γ Λ : Type*) where
  window : WindowConfig Γ Λ
  leftRemaining : ℕ
  rightRemaining : ℕ

/-- A bounded work step and one outward move of each clock.  A clock that
would cross its wall has no running successor.  Genuine work halting is
already undefined in `WindowConfig.step`. -/
def step (M : TM0.Machine Γ Λ) (s : State Γ Λ) : Option (State Γ Λ) :=
  match s.leftRemaining, s.rightRemaining with
  | l + 1, r + 1 => (WindowConfig.step M s.window).map fun w => ⟨w, l, r⟩
  | _, _ => none

/-- Entry to verification checks actual machine halting and both clock ends. -/
def Terminal (M : TM0.Machine Γ Λ) (s : State Γ Λ) : Prop :=
  WindowConfig.Terminal M s.window ∧ s.leftRemaining = 0 ∧ s.rightRemaining = 0

def initialWindow (left right : ℕ) (input : List Γ) : WindowConfig Γ Λ :=
  ⟨default, List.replicate (left + 1) default, input.headI,
    input.tail ++ List.replicate (right + 1) default⟩

def initial (left right : ℕ) (input : List Γ) : State Γ Λ :=
  ⟨initialWindow left right input, left, right⟩

omit [Inhabited Γ] in
theorem step_fields (M : TM0.Machine Γ Λ) {s s' : State Γ Λ}
    (h : step M s = some s') :
    WindowConfig.step M s.window = some s'.window ∧
      s.leftRemaining = s'.leftRemaining + 1 ∧
      s.rightRemaining = s'.rightRemaining + 1 := by
  rcases s with ⟨w, l, r⟩
  cases l with
  | zero => simp [step] at h
  | succ l =>
    cases r with
    | zero => simp [step] at h
    | succ r =>
      obtain ⟨w', hw, hs⟩ := Option.map_eq_some_iff.mp h
      cases hs
      exact ⟨hw, rfl, rfl⟩

omit [Inhabited Γ] in
theorem terminal_no_successor (M : TM0.Machine Γ Λ) {s : State Γ Λ}
    (h : Terminal M s) : step M s = none := by
  unfold step
  rw [h.2.1]

omit [Inhabited Γ] in
theorem run_window (M : TM0.Machine Γ Λ) {n : ℕ} {s s' : State Γ Λ}
    (h : Run (step M) n s s') : Run (WindowConfig.step M) n s.window s'.window :=
  h.map State.window (fun hs => (step_fields M hs).1)

theorem run_machine (M : TM0.Machine Γ Λ) {n : ℕ} {s s' : State Γ Λ}
    (h : Run (step M) n s s') : Run (TM0.step M) n s.window.toCfg s'.window.toCfg :=
  (run_window M h).map WindowConfig.toCfg (WindowConfig.step_sound M)

omit [Inhabited Γ] in
theorem run_remaining (M : TM0.Machine Γ Λ) {n : ℕ} {s s' : State Γ Λ}
    (h : Run (step M) n s s') :
    s.leftRemaining = n + s'.leftRemaining ∧ s.rightRemaining = n + s'.rightRemaining := by
  induction h with
  | zero s => simp
  | succ hs _ ih =>
    obtain ⟨_, hl, hr⟩ := step_fields M hs
    constructor <;> omega

theorem initialWindow_toCfg (left right : ℕ) (input : List Γ) :
    (initialWindow (Λ := Λ) left right input).toCfg = TM0.init input := by
  have hleft : ListBlank.mk (List.replicate (left + 1) (default : Γ)) = ListBlank.mk [] := by
    simpa using WindowConfig.listBlank_append_padding ([] : List Γ) (left + 1)
  simp [initialWindow, WindowConfig.toCfg, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk',
    hleft, WindowConfig.listBlank_append_padding]

theorem initialWindow_buffered (n : ℕ) (input : List Γ) :
    WindowConfig.Buffered (n + 1) (initialWindow (Λ := Λ) n n input) := by
  simp [WindowConfig.Buffered, initialWindow]

theorem initialWindow_width (left right : ℕ) (input : List Γ) (hi : input ≠ []) :
    (initialWindow (Λ := Λ) left right input).width = left + right + input.length + 2 := by
  have hlen := List.length_pos_iff.mpr hi
  simp only [WindowConfig.width, initialWindow, List.length_replicate,
    List.length_append, List.length_tail]
  omega

/-- A genuine `n`-step tape computation fits in buffers of `n+1` cells and
is followed exactly by the two-clock bounded machine. -/
theorem lift_run (M : TM0.Machine Γ Λ) {n : ℕ} {a z : TM0.Cfg Γ Λ}
    (h : Run (TM0.step M) n a z) (hz : TM0.step M z = none) :
    ∀ w : WindowConfig Γ Λ, w.toCfg = a → WindowConfig.Buffered (n + 1) w →
      ∃ w', Run (step M) n ⟨w, n, n⟩ ⟨w', 0, 0⟩ ∧ WindowConfig.Terminal M w' := by
  induction h with
  | zero a =>
    intro w hw _
    refine ⟨w, .zero _, ?_⟩
    apply (WindowConfig.terminal_iff_step_none M w).mpr
    simpa [hw] using hz
  | @succ n a b z hs htail ih =>
    intro w hw hb
    have hb₁ : WindowConfig.Buffered 1 w := by
      simp only [WindowConfig.Buffered] at hb ⊢
      omega
    have heq := WindowConfig.step_commutes M w hb₁
    rw [hw, hs] at heq
    obtain ⟨w₁, hstep, hcfg⟩ := Option.map_eq_some_iff.mp heq
    have hb' := WindowConfig.buffered_step M hb hstep
    obtain ⟨w', hr, ht⟩ := ih hz w₁ hcfg hb'
    refine ⟨w', .succ ?_ hr, ht⟩
    simp [step, hstep]

/-- The finite clocked window can enter verification. -/
def Accepts (M : TM0.Machine Γ Λ) (input : List Γ) (left right : ℕ) : Prop :=
  ∃ n s, Run (step M) n (initial left right input) s ∧ Terminal M s

/-- Exact acceptance semantics, including the forced clock distances. -/
theorem accepts_iff (M : TM0.Machine Γ Λ) (input : List Γ) (left right : ℕ) :
    Accepts M input left right ↔
      ∃ n z, left = n ∧ right = n ∧ Run (TM0.step M) n (TM0.init input) z ∧
        TM0.step M z = none := by
  constructor
  · rintro ⟨n, s, hr, ht⟩
    have hc := run_remaining M hr
    have hm := run_machine M hr
    refine ⟨n, s.window.toCfg, ?_, ?_, ?_, ?_⟩
    · simpa [initial, ht.2.1] using hc.1
    · simpa [initial, ht.2.2] using hc.2
    · simpa [initial, initialWindow_toCfg] using hm
    · exact (WindowConfig.terminal_iff_step_none M s.window).mp ht.1
  · rintro ⟨n, z, hl, hr', hr, ht⟩
    subst left
    subst right
    obtain ⟨w', hrun, hterm⟩ := lift_run M hr ht (initialWindow n n input)
      (initialWindow_toCfg n n input) (initialWindow_buffered n input)
    exact ⟨n, ⟨w', 0, 0⟩, hrun, hterm, rfl, rfl⟩

theorem halts_iff_accepts (M : TM0.Machine Γ Λ) (input : List Γ) :
    (TM0.eval M input).Dom ↔ ∃ left right, Accepts M input left right := by
  change (StateTransition.eval (TM0.step M) (TM0.init input)).Dom ↔ _
  rw [eval_dom_iff]
  constructor
  · rintro ⟨n, z, hr, ht⟩
    exact ⟨n, n, (accepts_iff M input n n).mpr ⟨n, z, rfl, rfl, hr, ht⟩⟩
  · rintro ⟨left, right, h⟩
    obtain ⟨n, z, _, _, hr, ht⟩ := (accepts_iff M input left right).mp h
    exact ⟨n, z, hr, ht⟩

/-- There is exactly one possible pair of clock distances on a halting
input; arbitrary larger padding is rejected at the first genuine halt. -/
theorem canonical_padding (M : TM0.Machine Γ Λ) (input : List Γ)
    {l r l' r' : ℕ} (h : Accepts M input l r) (h' : Accepts M input l' r') :
    l = r ∧ l = l' ∧ r = r' := by
  obtain ⟨n, z, hl, hr, hn, hz⟩ := (accepts_iff M input l r).mp h
  obtain ⟨n', z', hl', hr', hn', hz'⟩ := (accepts_iff M input l' r').mp h'
  have heq := hn.terminal_unique hz hn' hz'
  exact ⟨by omega, by omega, by omega⟩

theorem canonical_width (M : TM0.Machine Γ Λ) (input : List Γ) (hi : input ≠ [])
    {l r : ℕ} (h : Accepts M input l r) :
    (initialWindow (Λ := Λ) l r input).width = 2 * (l + 1) + input.length := by
  have hsame := (canonical_padding M input h h).1
  rw [initialWindow_width l r input hi]
  omega

omit [Inhabited Γ] in
/-- R1 for arbitrary bounded clock states, not only initialized states. -/
theorem no_cycle_to_terminal (M : TM0.Machine Γ Λ) {a z : State Γ Λ} {n m : ℕ}
    (hn : 0 < n) (hcycle : Run (step M) n a a) (hpath : Run (step M) m a z)
    (hz : Terminal M z) : False :=
  FunctionalTrace.no_cycle_to_terminal hn hcycle hpath (terminal_no_successor M hz)

/-- Fixed universal-machine specialization with no supplied correctness field. -/
theorem wordHalts_iff_accepts (β : BinaryWord) :
    WordHalts β ↔ ∃ left right,
      Accepts UniversalCausalInterpreter.machine (tapeInput (encodeWord β)) left right := by
  rw [← UniversalCausalInterpreter.machine_correct β]
  exact halts_iff_accepts _ _

end TuranUniversality.Computation.ClockedWindow
