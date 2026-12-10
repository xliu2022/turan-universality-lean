module

public import TuranUniversality.Computation.ClockedPositions
public import TuranUniversality.Computation.ClockedFrameCodec

/-!
# Actual product running rows are exact clocked-window trajectories

The finite work window is decoded from the unique actual head.  Its two
countdowns are decoded from the two other actual position tracks.  Thus a
running edge is the concrete `ClockedWindow.step`, and verification entry
is its real halting-and-zero-clock terminal condition.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing Cellular FunctionalTrace
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

noncomputable def clockState (hp : F.phase ≠ .initial) : ClockedWindow.State Γ Λ :=
  ⟨F.window hp, F.leftRemaining, F.rightRemaining⟩

theorem clockState_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) :
    ClockedWindow.step M (F.clockState (by simp [hp])) = some (G.clockState (by simp [hq])) := by
  obtain ⟨hl, hr⟩ := F.remaining_step hp hq h
  have hw := F.window_step hp G hq (F.fullStep_interior h)
  change ClockedWindow.step M ⟨F.window _, F.leftRemaining, F.rightRemaining⟩ =
    some ⟨G.window _, G.leftRemaining, G.rightRemaining⟩
  simp only [ClockedWindow.step, hl, hr, hw, Option.map_some]

theorem window_halts_at_launch {G : Frame M n} (hp : F.phase = .running)
    (hq : G.phase = .verification) (h : F.FullStep G) :
    WindowConfig.Terminal M (F.window (by simp [hp])) := by
  have he := (F.fullStep_interior h F.workPosition).2
  have hip := (F.phase_eq (LocalSystem.centerIndex F.workPosition)).trans hp
  have hiq := (G.phase_eq (LocalSystem.centerIndex F.workPosition)).trans hq
  simp only [AuxiliaryEvolution, hip] at he
  rcases he with he | he
  · have hh := he.1
    rw [hiq] at hh
    cases hh
  · have hh := he.2.1
    unfold HeadHalted at hh
    rw [F.workCell_at_position (by simp [hp])] at hh
    exact hh _ rfl

theorem clockState_terminal_at_launch {G : Frame M n} (hp : F.phase = .running)
    (hq : G.phase = .verification) (h : F.FullStep G) :
    ClockedWindow.Terminal M (F.clockState (by simp [hp])) :=
  ⟨F.window_halts_at_launch hp hq h, F.verification_clock_ends hp hq h⟩

/-- Initialization loads the exact immutable input track into the actual
machine cells; the auxiliary positions remain the already checked words. -/
theorem initial_machineRow {G : Frame M n} (hp : F.phase = .initial) (h : F.FullStep G) :
    G.machineRow = fun i => StaticInput.frozen (F.projectFrame.toFrame.static i) := by
  have hs := F.projectFrame.step G.projectFrame (F.project_evolution G (F.fullStep_interior h))
  have hs' := CausalRun.step_to_resetStep M _ hs
  rw [F.projectFrame.initial_dynamic (by simp [Frame.project_phase, hp, coarse])] at hs'
  have hd := ResetProtocol.step_from_initial M _ hs'
  exact congrArg ResetProtocol.data hd

/-- The initialized machine window is the exact padded input, read from
actual static-prefix validity rather than supplied as a configuration. -/
theorem initial_window (input : List Γ) {G : Frame M n} (hp : F.phase = .initial)
    (hq : G.phase = .running) (h : F.FullStep G)
    (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static)) :
    ∃ k c a v, input = a :: v ∧
      G.window (by simp [hq]) = StaticInput.paddedWindow k (c + 1) a v := by
  obtain ⟨k, c, a, v, hin, hs⟩ := StaticInput.frozen_valid (Λ := Λ) hv
  have hcells : List.ofFn G.machineRow = StaticInput.frozenCells (Λ := Λ) k (c + 1) a v := by
    rw [F.initial_machineRow hp h]
    change List.ofFn (StaticInput.frozen ∘ F.projectFrame.toFrame.static) = _
    rw [← List.map_ofFn]
    simpa [StaticInput.frozenCells, List.map_append, List.map_map, Function.comp_def,
      Cellular.blankCell] using hs
  have hw : (StaticInput.paddedWindow (Λ := Λ) k (c + 1) a v).width = n := by
    rw [← StaticInput.frozenCells_length, ← hcells, List.length_ofFn]
  have hr : restrict n (windowRow (StaticInput.paddedWindow (Λ := Λ) k (c + 1) a v)) = G.machineRow := by
    funext i
    change windowRow (StaticInput.paddedWindow (Λ := Λ) k (c + 1) a v) (i.val : ℤ) = G.machineRow i
    rw [StaticInput.paddedWindow_at, ← hcells, List.getI_eq_getElem _ (by simp)]
    simp
  exact ⟨k, c, a, v, hin, (G.window_unique _ _ hw hr).symm⟩

theorem initial_window_toCfg (input : List Γ) {G : Frame M n} (hp : F.phase = .initial)
    (hq : G.phase = .running) (h : F.FullStep G)
    (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static)) :
    (G.window (by simp [hq])).toCfg = TM0.init input := by
  obtain ⟨k, c, a, v, hin, hw⟩ := F.initial_window input hp hq h hv
  rw [hw, StaticInput.paddedWindow_toCfg, hin]

end Frame

/-- An actual finite running trace reads as an exact-length trajectory of
the concrete bounded work machine and the two outward clocks. -/
theorem running_clock_run (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n) (hphase : ∀ t, (rows t).phase = .running)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ)) :
    Run (ClockedWindow.step M) T
      ((rows 0).clockState (by simp [hphase]))
      ((rows (Fin.last T)).clockState (by simp [hphase])) := by
  have hrun (t : Fin (T + 1)) : Run (ClockedWindow.step M) t.val
      ((rows 0).clockState (by simp [hphase])) ((rows t).clockState (by simp [hphase])) := by
    refine Fin.induction (.zero _) (fun j ih => ?_) t
    exact ih.tail ((rows j.castSucc).clockState_step (hphase _) (hphase _) (hstep j))
  exact hrun (Fin.last T)

/-- The exact number of actual work steps equals each initial remaining
clock distance and is the first genuine TM0 halting time. -/
theorem running_trace_time (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n) (hphase : ∀ t, (rows t).phase = .running)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))
    (finish : Frame M n) (hf : finish.phase = .verification)
    (hlaunch : (rows (Fin.last T)).FullStep finish) :
    (rows 0).leftRemaining = T ∧ (rows 0).rightRemaining = T ∧
      Run (TM0.step M) T ((rows 0).window (by simp [hphase])).toCfg
        ((rows (Fin.last T)).window (by simp [hphase])).toCfg ∧
      TM0.step M ((rows (Fin.last T)).window (by simp [hphase])).toCfg = none := by
  have hrun := running_clock_run M rows hphase hstep
  have ht := (rows (Fin.last T)).clockState_terminal_at_launch (hphase _) hf hlaunch
  have hclock := ClockedWindow.run_remaining M hrun
  have hmachine := ClockedWindow.run_machine M hrun
  have hl : (rows (Fin.last T)).leftRemaining = 0 := ht.2.1
  have hr : (rows (Fin.last T)).rightRemaining = 0 := ht.2.2
  refine ⟨?_, ?_, hmachine, (WindowConfig.terminal_iff_step_none M _).mp ht.1⟩
  · simpa only [Frame.clockState, hl, Nat.add_zero] using hclock.1
  · simpa only [Frame.clockState, hr, Nat.add_zero] using hclock.2

end TuranUniversality.Computation.ClockedLocalSystem
