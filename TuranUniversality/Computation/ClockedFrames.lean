module

public import TuranUniversality.Computation.ClockedLocalSystem
public import TuranUniversality.Computation.ClockedWindow

/-!
# Reading actual positions and machine semantics from product wall frames

All positions below are derived from neighboring finite track records.
No unique-head or well-formed finite-machine configuration is assumed.
The soundness theorem projects the actual new rows into the already proved
causal simulation; finite input-prefix checks remain explicit local data.
-/

@[expose] public section

namespace TuranUniversality.Computation.PositionTrack

theorem tail_chain (p : Mark) (s : List Mark) :
    Tail p s ↔ (p :: s).IsChain Adjacent ∧ Ends ((p :: s).getLast (by simp)) := by
  induction s generalizing p with
  | nil => simp [Tail]
  | cons q s ih => simp [Tail, ih, List.isChain_cons_cons, and_assoc]

theorem accepted_checks_iff {n : ℕ} (f : Fin (n + 1) → Mark) :
    Accepted (List.ofFn f) ↔ Starts (f 0) ∧
      (∀ i (hi : i + 1 < n + 1),
        Adjacent (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧ Ends (f (Fin.last n)) := by
  have h := tail_chain (f 0) (List.ofFn fun i : Fin n => f i.succ)
  simp only [← List.ofFn_succ, List.isChain_ofFn, List.getLast_ofFn_succ] at h
  rw [List.ofFn_succ]
  change (Starts (f 0) ∧ Tail (f 0) (List.ofFn fun i : Fin n => f i.succ)) ↔ _
  rw [h]

@[simp] theorem leftUpdate_head_iff {n : ℕ} (j i : Fin n) :
    leftUpdate (mark j) i = .head ↔ j.val = i.val + 1 := by
  simp only [leftUpdate, leftLocal, mark]
  split_ifs <;> simp_all <;> omega

@[simp] theorem rightUpdate_head_iff {n : ℕ} (j i : Fin n) :
    rightUpdate (mark j) i = .head ↔ i.val = j.val + 1 := by
  simp only [rightUpdate, rightLocal, mark]
  split_ifs <;> simp_all <;> omega

theorem leftLocal_rank {a b : Mark} (h : Adjacent a b) :
    rank a ≤ rank (leftLocal a b) := by
  cases a <;> cases b <;> simp_all [Adjacent, leftLocal, rank]

theorem leftLocal_head_rank {b : Mark} (h : Adjacent .head b) :
    rank Mark.head < rank (leftLocal .head b) := by
  rw [head_next h]
  decide

end TuranUniversality.Computation.PositionTrack

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing Cellular
open PositionTrack (Mark)

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

def track (pick : Tracks → Mark) : Fin n → Mark :=
  fun i => pick (F.label (LocalSystem.centerIndex i)).tracks

theorem cell_at (i : Fin n) :
    (F.label (LocalSystem.centerIndex i)).label =
      .cell (F.projectFrame.toFrame.static i) (F.projectFrame.toFrame.dynamic i) :=
  F.projectFrame.toFrame.cell_at i

theorem unary (i : Fin (n + 2)) : Unary M (F.label i) := by
  refine Fin.induction ((F.horizontal 0).2.2.1) (fun j _ => ?_) i
  exact (F.horizontal j).2.2.2.1

theorem track_starts {m : ℕ} (F : Frame M (m + 1)) (pick : Tracks → Mark)
    (hp : ∀ i : Fin (m + 2), TrackPair pick (F.label i.castSucc) (F.label i.succ)) :
    PositionTrack.Starts (F.track pick 0) := by
  have h := hp 0
  change TrackPair pick (F.label 0) (F.label (LocalSystem.centerIndex 0)) at h
  simpa only [TrackPair, F.left_wall, F.cell_at, track] using h

theorem track_ends {m : ℕ} (F : Frame M (m + 1)) (pick : Tracks → Mark)
    (hp : ∀ i : Fin (m + 2), TrackPair pick (F.label i.castSucc) (F.label i.succ)) :
    PositionTrack.Ends (F.track pick (Fin.last m)) := by
  have h := hp (Fin.last (m + 1))
  change TrackPair pick (F.label (LocalSystem.centerIndex (Fin.last m)))
    (F.label (Fin.last (m + 2))) at h
  simpa only [TrackPair, F.cell_at, F.right_wall, track] using h

theorem track_adjacent (pick : Tracks → Mark)
    (hp : ∀ i : Fin (n + 1), TrackPair pick (F.label i.castSucc) (F.label i.succ))
    (i : ℕ) (hi : i + 1 < n) :
    PositionTrack.Adjacent (F.track pick ⟨i, by omega⟩) (F.track pick ⟨i + 1, hi⟩) := by
  have h := hp ⟨i + 1, by omega⟩
  change TrackPair pick (F.label (LocalSystem.centerIndex ⟨i, by omega⟩))
    (F.label (LocalSystem.centerIndex ⟨i + 1, hi⟩)) at h
  simpa only [TrackPair, F.cell_at, track] using h

theorem track_accepted (pick : Tracks → Mark)
    (hp : ∀ i : Fin (n + 1), TrackPair pick (F.label i.castSucc) (F.label i.succ)) :
    PositionTrack.Accepted (List.ofFn (F.track pick)) := by
  have hn := F.projectFrame.toFrame.width_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (PositionTrack.accepted_checks_iff _).mpr
    ⟨F.track_starts pick hp, F.track_adjacent pick hp, F.track_ends pick hp⟩

theorem work_accepted : PositionTrack.Accepted (List.ofFn (F.track Tracks.work)) :=
  F.track_accepted Tracks.work (fun i => (F.horizontal i).2.2.2.2.1)

theorem leftClock_accepted : PositionTrack.Accepted (List.ofFn (F.track Tracks.leftClock)) :=
  F.track_accepted Tracks.leftClock (fun i => (F.horizontal i).2.2.2.2.2.1)

theorem rightClock_accepted : PositionTrack.Accepted (List.ofFn (F.track Tracks.rightClock)) :=
  F.track_accepted Tracks.rightClock (fun i => (F.horizontal i).2.2.2.2.2.2.1)

noncomputable def workPosition : Fin n :=
  Classical.choose ((PositionTrack.accepted_ofFn_iff _).mp F.work_accepted)

noncomputable def leftPosition : Fin n :=
  Classical.choose ((PositionTrack.accepted_ofFn_iff _).mp F.leftClock_accepted)

noncomputable def rightPosition : Fin n :=
  Classical.choose ((PositionTrack.accepted_ofFn_iff _).mp F.rightClock_accepted)

theorem work_track : F.track Tracks.work = PositionTrack.mark F.workPosition :=
  Classical.choose_spec ((PositionTrack.accepted_ofFn_iff _).mp F.work_accepted)

theorem left_track : F.track Tracks.leftClock = PositionTrack.mark F.leftPosition :=
  Classical.choose_spec ((PositionTrack.accepted_ofFn_iff _).mp F.leftClock_accepted)

theorem right_track : F.track Tracks.rightClock = PositionTrack.mark F.rightPosition :=
  Classical.choose_spec ((PositionTrack.accepted_ofFn_iff _).mp F.rightClock_accepted)

theorem left_head : (F.label (LocalSystem.centerIndex F.leftPosition)).tracks.leftClock = .head := by
  exact (congrFun F.left_track F.leftPosition).trans ((PositionTrack.mark_head_iff _ _).mpr rfl)

theorem right_head : (F.label (LocalSystem.centerIndex F.rightPosition)).tracks.rightClock = .head := by
  exact (congrFun F.right_track F.rightPosition).trans ((PositionTrack.mark_head_iff _ _).mpr rfl)

end Frame

/-- A finite path of the new literal product tables, with the exact local
input-prefix tests, implies true TM0 halting.  No frame simulation hypothesis
or injectivity of the alphabet projection is required. -/
theorem trace_halts (M : TM0.Machine Γ Λ) (input : List Γ) {n T : ℕ} (hT : 0 < T)
    (rows : Fin (T + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hTlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, ∀ i : Fin n,
      Evolution M ((rows t.castSucc).label (LocalSystem.leftIndex i))
        ((rows t.castSucc).label (LocalSystem.centerIndex i))
        ((rows t.castSucc).label (LocalSystem.rightIndex i))
        ((rows t.succ).label (LocalSystem.centerIndex i)))
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
      ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
        LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
          (CausalLocalSystem.inputSymbols input)[j]?) :
    (TM0.eval M input).Dom := by
  apply CausalLocalSystem.trace_halts M input hT (fun t => (rows t).projectFrame)
  · simp only [Frame.project_phase, h0, coarse]
  · simp only [Frame.project_phase, hTlast, coarse]
  · exact fun t => (rows t.castSucc).project_evolution (rows t.succ) (hstep t)
  · exact hprefix

/-- The new finite product is specialized to the already proved universal
interpreter, so its accepted input is the actual halting predicate. -/
theorem trace_wordHalts (β : BinaryWord) {n T : ℕ} (hT : 0 < T)
    (rows : Fin (T + 1) → Frame UniversalCausalInterpreter.machine n)
    (h0 : (rows 0).phase = .initial) (hTlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, ∀ i : Fin n,
      Evolution UniversalCausalInterpreter.machine ((rows t.castSucc).label (LocalSystem.leftIndex i))
        ((rows t.castSucc).label (LocalSystem.centerIndex i))
        ((rows t.castSucc).label (LocalSystem.rightIndex i))
        ((rows t.succ).label (LocalSystem.centerIndex i)))
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
      ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols (tapeInput (encodeWord β))).length →
        LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
          (CausalLocalSystem.inputSymbols (tapeInput (encodeWord β)))[j]?) : WordHalts β :=
  (UniversalCausalInterpreter.machine_correct β).mp
    (trace_halts _ _ hT rows h0 hTlast hstep hprefix)

end TuranUniversality.Computation.ClockedLocalSystem
