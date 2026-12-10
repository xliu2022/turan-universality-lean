module

public import TuranUniversality.Computation.ClockedHeight
public import TuranUniversality.Computation.ClockedPositions

/-!
# Exact boundary flags and the unique seed on actual complete histories

The initial row's unique Start is read from its actual position grammar.
Rotating all rows by that one column puts the seed at column zero and keeps
all horizontal and radius-one transition checks.  No wall is renamed a seed.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem seed_eq_true_iff (s : State Γ Λ) :
    seed s = true ↔ s.phase = .initial ∧ LocalSystem.IsStart s.label := by
  rcases s with ⟨p, l, tr⟩
  cases p <;> cases l with
  | leftWall => simp [seed, project, coarse, CausalLocalSystem.seed, LocalSystem.IsStart]
  | rightWall => simp [seed, project, coarse, CausalLocalSystem.seed, LocalSystem.IsStart]
  | cell st d => cases st <;> simp [seed, project, coarse, CausalLocalSystem.seed, LocalSystem.IsStart]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

theorem seed_center_iff (hp : F.phase = .initial) (i : Fin n) :
    seed (F.label (LocalSystem.centerIndex i)) = true ↔ i = F.workPosition := by
  have hu := (F.unary (LocalSystem.centerIndex i)).1
  rw [F.cell_at, F.phase_eq, hp] at hu
  have hphase := (F.phase_eq (LocalSystem.centerIndex i)).trans hp
  rw [seed_eq_true_iff, hphase, and_iff_right rfl]
  calc
    LocalSystem.IsStart (F.label (LocalSystem.centerIndex i)).label ↔ F.track Tracks.work i = .head := by
      rw [F.cell_at]
      change _ ↔ (F.label (LocalSystem.centerIndex i)).tracks.work = .head
      rw [hu.1]
      cases F.projectFrame.toFrame.static i <;> simp [LocalSystem.IsStart, staticWork]
    _ ↔ i = F.workPosition := by rw [F.work_track, PositionTrack.mark_head_iff]

theorem seed_iff (hp : F.phase = .initial) (i : Fin (n + 2)) :
    seed (F.label i) = true ↔ i = LocalSystem.centerIndex F.workPosition := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    rw [hi, seed_eq_true_iff, F.left_wall]
    simp [LocalSystem.IsStart, LocalSystem.centerIndex, Fin.ext_iff]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      rw [hi, seed_eq_true_iff, F.right_wall]
      have hw := F.workPosition.isLt
      simp only [LocalSystem.IsStart, and_false, false_iff, Fin.ext_iff,
        Fin.val_last, LocalSystem.centerIndex]
      omega
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hij : i = LocalSystem.centerIndex j := by
        apply Fin.ext
        change i.val = (i.val - 1) + 1
        omega
      rw [hij, F.seed_center_iff hp j]
      constructor
      · exact congrArg LocalSystem.centerIndex
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change j.val + 1 = F.workPosition.val + 1 at hv
        omega

end Frame

section Trace
variable {M : TM0.Machine Γ Λ} {n T : ℕ}
  (rows : Fin (T + 1) → Frame M n)
  (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last T)).phase = .terminal)
  (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))

include h0 hstep in
theorem trace_initial_phase_iff (t : Fin (T + 1)) : (rows t).phase = .initial ↔ t = 0 := by
  constructor
  · intro ht
    by_contra hnot
    have htpos : 0 < t.val := by
      by_contra hp
      exact hnot (Fin.ext (show t.val = 0 by omega))
    let p : Fin T := ⟨t.val - 1, by omega⟩
    have hp : p.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
    have he := rowStep_noninitial M ((rows p.castSucc).fullStep_rowStep (hstep p))
    exact he (by simpa only [hp, rowPhase, Frame.phase] using ht)
  · rintro rfl
    exact h0

include hlast hstep in
theorem trace_terminal_phase_iff (t : Fin (T + 1)) :
    (rows t).phase = .terminal ↔ t = Fin.last T := by
  constructor
  · intro ht
    by_contra hnot
    have hlt : t.val < T := by
      by_contra hge
      exact hnot (Fin.ext (show t.val = T by omega))
    let p : Fin T := ⟨t.val, hlt⟩
    have hp : p.castSucc = t := rfl
    exact row_terminal_no_successor M (by simpa only [hp, rowPhase, Frame.phase] using ht)
      ((rows p.castSucc).fullStep_rowStep (hstep p))
  · rintro rfl
    exact hlast

noncomputable def seedIndex : Fin (n + 2) := LocalSystem.centerIndex (rows 0).workPosition

include h0 hstep in
theorem trace_seed_iff (t : Fin (T + 1)) (i : Fin (n + 2)) :
    seed ((rows t).label i) = true ↔ t = 0 ∧ i = seedIndex rows := by
  constructor
  · intro hs
    have hp := (seed_eq_true_iff _).mp hs |>.1
    rw [(rows t).phase_eq] at hp
    have ht := (trace_initial_phase_iff rows h0 hstep t).mp hp
    subst t
    exact ⟨rfl, ((rows 0).seed_iff h0 i).mp hs⟩
  · rintro ⟨rfl, hi⟩
    exact ((rows 0).seed_iff h0 i).mpr hi

/-- Rotate the actual horizontal cycle, preserving its direction. -/
noncomputable def rotatedLabel (t : Fin (T + 1)) (i : Fin (n + 2)) : State Γ Λ :=
  (rows t).label (i + seedIndex rows)

include h0 hstep in
theorem rotated_initial_iff (t : Fin (T + 1)) (i : Fin (n + 2)) :
    initial (rotatedLabel rows t i) = true ↔ t = 0 := by
  simp only [rotatedLabel, initial, beq_iff_eq, (rows t).phase_eq]
  exact trace_initial_phase_iff rows h0 hstep t

include hlast hstep in
theorem rotated_terminal_iff (t : Fin (T + 1)) (i : Fin (n + 2)) :
    terminal (rotatedLabel rows t i) = true ↔ t = Fin.last T := by
  simp only [rotatedLabel, terminal, beq_iff_eq, (rows t).phase_eq]
  exact trace_terminal_phase_iff rows hlast hstep t

include h0 hstep in
theorem rotated_seed_iff (t : Fin (T + 1)) (i : Fin (n + 2)) :
    seed (rotatedLabel rows t i) = true ↔ t = 0 ∧ i = 0 := by
  rw [rotatedLabel, trace_seed_iff rows h0 hstep]
  simp

theorem rotated_horizontal (t : Fin (T + 1)) (i : Fin (n + 2)) :
    Horizontal M (rotatedLabel rows t i) (rotatedLabel rows t (finRotate (n + 2) i)) := by
  have h := (rows t).rowLegal (i + seedIndex rows)
  simpa only [rotatedLabel, finRotate_apply, add_assoc, add_comm, add_left_comm] using h

include hstep in
theorem rotated_evolution (t : Fin T) (i : Fin (n + 2)) :
    Evolution M (rotatedLabel rows t.castSucc ((finRotate (n + 2)).symm i))
      (rotatedLabel rows t.castSucc i) (rotatedLabel rows t.castSucc (finRotate (n + 2) i))
      (rotatedLabel rows t.succ i) := by
  have h := hstep t (i + seedIndex rows)
  simpa only [rotatedLabel, finRotate_apply, finRotate_symm_apply, sub_eq_add_neg,
    add_assoc, add_comm, add_left_comm] using h

theorem rotate_iterate_add (i j : Fin (n + 2)) (k : ℕ) :
    (finRotate (n + 2))^[k] (i + j) = (finRotate (n + 2))^[k] i + j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, finRotate_apply,
      add_comm, add_left_comm]

/-- The exact input-prefix checks are preserved by the same actual column
rotation that places the unique Start at zero. -/
theorem rotated_prefix (input : List Γ)
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
      ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
        LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
          (CausalLocalSystem.inputSymbols input)[j]?)
    (i : Fin (n + 2)) (hi : LocalSystem.IsStart (rotatedLabel rows 0 i).label)
    (j : ℕ) (hj : j < (CausalLocalSystem.inputSymbols input).length) :
    LocalSystem.staticPart (rotatedLabel rows 0 ((finRotate (n + 2))^[j] i)).label =
      (CausalLocalSystem.inputSymbols input)[j]? := by
  have h := hprefix (i + seedIndex rows) hi j hj
  simpa only [rotatedLabel, rotate_iterate_add] using h

end Trace

end TuranUniversality.Computation.ClockedLocalSystem
