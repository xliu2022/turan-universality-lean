module

public import TuranUniversality.Computation.ClockedFrameRun

/-!
# Determinism of every actual wall-frame history

The unique genuine work head decides whether running continues or enters
verification.  All other data are fixed by the local transition table.
This proves determinism on arbitrary admissible wall frames, including
unreachable ones; it is not a correctness field imposed on a construction.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing FunctionalTrace
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ}

theorem eq_of_labels {F G : Frame M n} (h : F.label = G.label) : F = G := by
  cases F
  cases G
  cases h
  rfl

theorem label_eq_of_data (F G : Frame M n)
    (hs : F.projectFrame.toFrame.static = G.projectFrame.toFrame.static)
    (hd : F.projectFrame.toFrame.dynamic = G.projectFrame.toFrame.dynamic)
    (i : Fin (n + 2)) : (F.label i).label = (G.label i).label := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp only [hi, F.left_wall, G.left_wall]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp only [hi, F.right_wall, G.right_wall]
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex j := Fin.ext (by change i.val = i.val - 1 + 1; omega)
      rw [hi, F.cell_at, G.cell_at, hs, hd]

theorem fullStep_static {F G : Frame M n} (h : F.FullStep G) :
    G.projectFrame.toFrame.static = F.projectFrame.toFrame.static :=
  F.projectFrame.static_eq_of_evolution G.projectFrame (F.project_evolution G (F.fullStep_interior h))

theorem initial_successor_phase {F G : Frame M n} (hp : F.phase = .initial) (h : F.FullStep G) :
    G.phase = .running := by
  have he := (h 0).2
  change (F.label 0).phase = .initial at hp
  simp only [AuxiliaryEvolution, hp] at he
  exact he.1

theorem initial_successor_unique {F G H : Frame M n} (hp : F.phase = .initial)
    (hg : F.FullStep G) (hh : F.FullStep H) : G = H := by
  have hgp := initial_successor_phase hp hg
  have hhp := initial_successor_phase hp hh
  have hstatic := (fullStep_static hg).trans (fullStep_static hh).symm
  have hdynamic : G.projectFrame.toFrame.dynamic = H.projectFrame.toFrame.dynamic := by
    rw [G.running_dynamic hgp, H.running_dynamic hhp, F.initial_machineRow hp hg,
      F.initial_machineRow hp hh]
  apply eq_of_labels
  funext i
  apply State.ext
  · rw [G.phase_eq, H.phase_eq, hgp, hhp]
  · exact label_eq_of_data G H hstatic hdynamic i
  · have hgi := (hg i).2
    have hhi := (hh i).2
    rw [AuxiliaryEvolution, F.phase_eq, hp] at hgi hhi
    exact hgi.2.trans hhi.2.symm

/-- The actual work head rules out the two possible running destination
stages occurring at once. -/
theorem running_successor_phase_unique {F G H : Frame M n} (hp : F.phase = .running)
    (hg : F.FullStep G) (hh : F.FullStep H) : G.phase = H.phase := by
  let i := LocalSystem.centerIndex F.workPosition
  have hgi := (hg i).2
  have hhi := (hh i).2
  rw [AuxiliaryEvolution, F.phase_eq, hp] at hgi hhi
  rcases hgi with hgi | hgi <;> rcases hhi with hhi | hhi
  · have hgp := hgi.1
    have hhp := hhi.1
    rw [G.phase_eq] at hgp
    rw [H.phase_eq] at hhp
    rw [hgp, hhp]
  · have hr := hgi.2.1
    have hv := hhi.2.1
    unfold HeadRunning at hr
    unfold HeadHalted at hv
    dsimp only [i] at hr hv
    rw [F.workCell_at_position (by simp [hp])] at hr hv
    exact (hr _ rfl (hv _ rfl)).elim
  · have hv := hgi.2.1
    have hr := hhi.2.1
    unfold HeadRunning at hr
    unfold HeadHalted at hv
    dsimp only [i] at hr hv
    rw [F.workCell_at_position (by simp [hp])] at hr hv
    exact (hr _ rfl (hv _ rfl)).elim
  · have hgp := hgi.1
    have hhp := hhi.1
    rw [G.phase_eq] at hgp
    rw [H.phase_eq] at hhp
    rw [hgp, hhp]

theorem running_successor_unique {F G H : Frame M n} (hp : F.phase = .running)
    (hg : F.FullStep G) (hh : F.FullStep H) : G = H := by
  have hsame := running_successor_phase_unique hp hg hh
  have hcases := rowStep_running_phase M hp (F.fullStep_rowStep hg)
  rcases hcases with hgp | hgp
  · change G.phase = .running at hgp
    have hhp : H.phase = .running := hsame.symm.trans hgp
    have hstatic := (fullStep_static hg).trans (fullStep_static hh).symm
    have hm : G.machineRow = H.machineRow :=
      (F.machineRow_update hp G (F.fullStep_interior hg)).symm.trans
        (F.machineRow_update hp H (F.fullStep_interior hh))
    have hdynamic : G.projectFrame.toFrame.dynamic = H.projectFrame.toFrame.dynamic := by
      rw [G.running_dynamic hgp, H.running_dynamic hhp, hm]
    apply eq_of_labels
    funext i
    apply State.ext
    · rw [G.phase_eq, H.phase_eq, hsame]
    · exact label_eq_of_data G H hstatic hdynamic i
    · have hgi := (hg i).2
      have hhi := (hh i).2
      rw [AuxiliaryEvolution, F.phase_eq, hp] at hgi hhi
      rcases hgi with hgi | hgi
      swap
      · have hc := hgi.1
        rw [G.phase_eq, hgp] at hc
        cases hc
      rcases hhi with hhi | hhi
      swap
      · have hc := hhi.1
        rw [H.phase_eq, hhp] at hc
        cases hc
      exact Tracks.ext (hgi.2.2.1.trans hhi.2.2.1.symm)
        (hgi.2.2.2.1.trans hhi.2.2.2.1.symm)
        (hgi.2.2.2.2.1.trans hhi.2.2.2.2.1.symm)
        (hgi.2.2.2.2.2.trans hhi.2.2.2.2.2.symm)
  · change G.phase = .verification at hgp
    have hhp : H.phase = .verification := hsame.symm.trans hgp
    apply eq_of_labels
    funext i
    have hgi := (hg i).2
    have hhi := (hh i).2
    rw [AuxiliaryEvolution, F.phase_eq, hp] at hgi hhi
    rcases hgi with hgi | hgi
    · have hc := hgi.1
      rw [G.phase_eq, hgp] at hc
      cases hc
    rcases hhi with hhi | hhi
    · have hc := hhi.1
      rw [H.phase_eq, hhp] at hc
      cases hc
    refine State.ext (by rw [G.phase_eq, H.phase_eq, hsame])
      (hgi.2.2.2.1.trans hhi.2.2.2.1.symm) ?_
    exact Tracks.ext (hgi.2.2.2.2.1.trans hhi.2.2.2.2.1.symm)
      (hgi.2.2.2.2.2.1.trans hhi.2.2.2.2.2.1.symm)
      (hgi.2.2.2.2.2.2.1.trans hhi.2.2.2.2.2.2.1.symm)
      (hgi.2.2.2.2.2.2.2.trans hhi.2.2.2.2.2.2.2.symm)

/-- Every actual wall frame has at most one actual successor frame. -/
theorem fullStep_deterministic {F G H : Frame M n} (hg : F.FullStep G) (hh : F.FullStep H) : G = H := by
  cases hp : F.phase with
  | initial => exact initial_successor_unique hp hg hh
  | running => exact running_successor_unique hp hg hh
  | verification =>
    apply eq_of_labels
    funext i
    exact verification_deterministic M ((F.phase_eq i).trans hp) (hg i) (hh i)
  | terminal => exact (row_terminal_no_successor M hp (F.fullStep_rowStep hg)).elim

/-- The partial function obtained from the actual finite local table.
Uniqueness is a theorem above, not an input to this definition. -/
noncomputable def partialStep (M : TM0.Machine Γ Λ) (n : ℕ) (F : Frame M n) : Option (Frame M n) := by
  classical
  exact if h : ∃ G, F.FullStep G then some (Classical.choose h) else none

theorem partialStep_eq_some {F G : Frame M n} : partialStep M n F = some G ↔ F.FullStep G := by
  classical
  unfold partialStep
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro hg
      simpa only [Option.some.inj hg] using hc
    · intro hg
      rw [fullStep_deterministic hc hg]
  · simp only [false_iff]
    exact fun hg => h ⟨G, hg⟩

theorem partialStep_terminal {F : Frame M n} (hp : F.phase = .terminal) : partialStep M n F = none := by
  classical
  unfold partialStep
  have hn : ¬∃ G, F.FullStep G := by
    rintro ⟨G, h⟩
    exact row_terminal_no_successor M hp (F.fullStep_rowStep h)
  simp [hn]

end Frame

/-- The actual frame trace is also an exact trace of its proved partial
function, retaining every label and every auxiliary track. -/
theorem fullStep_run (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ)) :
    Run (Frame.partialStep M n) T (rows 0) (rows (Fin.last T)) := by
  have hr (t : Fin (T + 1)) : Run (Frame.partialStep M n) t.val (rows 0) (rows t) := by
    refine Fin.induction (.zero _) (fun j ih => ?_) t
    exact ih.tail (Frame.partialStep_eq_some.mpr (hstep j))
  exact hr (Fin.last T)

end TuranUniversality.Computation.ClockedLocalSystem
