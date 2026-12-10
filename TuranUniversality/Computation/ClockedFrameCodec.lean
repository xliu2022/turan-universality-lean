module

public import TuranUniversality.Computation.WindowRowCodec
public import TuranUniversality.Computation.ClockedFrames

@[expose] public section

/-! # Actual clocked frames determine genuine finite tape windows

The work position is read from the finite position-track grammar. At every
noninitial stage the unary local rule identifies that position with the
unique actual machine head. This gives a canonical bounded configuration,
without assuming one as part of the row. A running-to-running local table
step is then exactly `WindowConfig.step`.
-/

namespace TuranUniversality.Computation.ClockedLocalSystem.Frame

open Turing Cellular

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
  {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

def machineRow : FiniteRow n Γ Λ := ResetProtocol.data F.projectFrame.toFrame.dynamic

theorem workCell_center (i : Fin n) :
    workCell (F.label (LocalSystem.centerIndex i)) = F.machineRow i := by
  simp only [workCell, F.cell_at, LocalSystem.dynamicPart, machineRow, ResetProtocol.data]

theorem work_track_head_iff (hphase : F.phase ≠ .initial) (i : Fin n) :
    F.track Tracks.work i = .head ↔ (F.machineRow i).2 ≠ none := by
  have hu := (F.unary (LocalSystem.centerIndex i)).1
  rw [F.cell_at, F.phase_eq] at hu
  cases hp : F.phase with
  | initial => exact (hphase hp).elim
  | running =>
      simpa only [hp, track, machineRow, ResetProtocol.data] using hu
  | verification =>
      simpa only [hp, track, machineRow, ResetProtocol.data] using hu
  | terminal =>
      simpa only [hp, track, machineRow, ResetProtocol.data] using hu

/-- The actual horizontal and unary rules force exactly one machine head. -/
theorem machineRow_singleHead (hphase : F.phase ≠ .initial) :
    WindowRowCodec.SingleHead F.machineRow F.workPosition := by
  intro i
  rw [← F.work_track_head_iff hphase i, F.work_track, PositionTrack.mark_head_iff]

noncomputable def window (hphase : F.phase ≠ .initial) : WindowConfig Γ Λ :=
  Classical.choose (WindowRowCodec.exists_window F.machineRow F.workPosition
    (F.machineRow_singleHead hphase))

theorem window_width (hphase : F.phase ≠ .initial) : (F.window hphase).width = n :=
  (Classical.choose_spec (WindowRowCodec.exists_window F.machineRow F.workPosition
    (F.machineRow_singleHead hphase))).1

theorem window_headPosition (hphase : F.phase ≠ .initial) :
    (F.window hphase).left.length = F.workPosition.val :=
  (Classical.choose_spec (WindowRowCodec.exists_window F.machineRow F.workPosition
    (F.machineRow_singleHead hphase))).2.1

theorem window_row (hphase : F.phase ≠ .initial) :
    restrict n (windowRow (F.window hphase)) = F.machineRow :=
  (Classical.choose_spec (WindowRowCodec.exists_window F.machineRow F.workPosition
    (F.machineRow_singleHead hphase))).2.2

theorem window_unique (hphase : F.phase ≠ .initial) (w : WindowConfig Γ Λ)
    (hw : w.width = n) (hr : restrict n (windowRow w) = F.machineRow) :
    w = F.window hphase :=
  WindowRowCodec.representation_unique F.machineRow hw (F.window_width hphase)
    hr (F.window_row hphase)

theorem workCell_at_position (hphase : F.phase ≠ .initial) :
    workCell (F.label (LocalSystem.centerIndex F.workPosition)) =
      ((F.window hphase).head, some (F.window hphase).state) := by
  rw [F.workCell_center]
  have hr := congrFun (F.window_row hphase) F.workPosition
  change windowRow (F.window hphase) (F.workPosition.val : ℤ) = F.machineRow F.workPosition at hr
  rw [← F.window_headPosition hphase, WindowRowCodec.windowRow_head] at hr
  exact hr.symm

theorem running_dynamic (hphase : F.phase = .running) :
    F.projectFrame.toFrame.dynamic = ResetProtocol.runningRow F.machineRow := by
  funext i
  have hc := F.projectFrame.consistent i
  change CausalLocalSystem.Consistent
    (coarse (F.label (LocalSystem.centerIndex i)).phase,
      (F.label (LocalSystem.centerIndex i)).label) at hc
  rw [F.cell_at, F.phase_eq, hphase] at hc
  apply Prod.ext
  · exact hc
  · rfl

theorem machineRow_update (hphase : F.phase = .running) (G : Frame M n)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) :
    finiteUpdate M F.machineRow = G.machineRow := by
  have hs := F.projectFrame.step G.projectFrame (F.project_evolution G h)
  rw [F.running_dynamic hphase] at hs
  exact (CausalRun.step_from_running M _ F.machineRow hs).2.symm

theorem headRunning_of_running_step (hphase : F.phase = .running) (G : Frame M n)
    (hG : G.phase = .running)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) (i : Fin n) :
    HeadRunning M (F.label (LocalSystem.centerIndex i)) := by
  have ha := (h i).2
  rw [AuxiliaryEvolution, F.phase_eq, hphase] at ha
  rcases ha with ha | ha
  · exact ha.2.1
  · have hp := ha.1
    rw [G.phase_eq, hG] at hp
    cases hp

theorem window_nonterminal_of_running_step (hphase : F.phase = .running) (G : Frame M n)
    (hG : G.phase = .running)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) :
    ¬WindowConfig.Terminal M (F.window (by simp [hphase])) := by
  have hh := F.headRunning_of_running_step hphase G hG h F.workPosition
  unfold HeadRunning at hh
  rw [F.workCell_at_position (by simp [hphase])] at hh
  exact hh _ rfl

/-- Every actual running local table transition is an actual machine step
between the two uniquely decoded finite configurations. -/
theorem window_step (hphase : F.phase = .running) (G : Frame M n)
    (hG : G.phase = .running)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) :
    WindowConfig.step M (F.window (by simp [hphase])) = some (G.window (by simp [hG])) :=
  WindowRowCodec.step_eq_of_representations M F.machineRow G.machineRow _ _
    (F.window_width _) (G.window_width _) (F.window_row _) (G.window_row _)
    (F.machineRow_update hphase G h) (F.window_nonterminal_of_running_step hphase G hG h)

theorem window_terminal (hphase : F.phase = .verification ∨ F.phase = .terminal) :
    WindowConfig.Terminal M (F.window (by rcases hphase with h | h <;> simp [h])) := by
  have hu := (F.unary (LocalSystem.centerIndex F.workPosition)).2
  rw [F.phase_eq] at hu
  have hh : HeadHalted M (F.label (LocalSystem.centerIndex F.workPosition)) := by
    rcases hphase with h | h <;> rw [h] at hu <;> exact hu.2
  unfold HeadHalted at hh
  rw [F.workCell_at_position (by rcases hphase with h | h <;> simp [h])] at hh
  exact hh _ rfl

end TuranUniversality.Computation.ClockedLocalSystem.Frame
