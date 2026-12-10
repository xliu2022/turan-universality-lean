module

public import TuranUniversality.Computation.ClockedTraceFlags
public import TuranUniversality.Computation.ClockedFrameRun

/-!
# Exact input distance between the two actual clock heads

The initial left clock is forced immediately before the unique Start by the
literal adjacent-pair table.  The static word and its prescribed input
prefix determine the distance from Start to the right clock's Finish.
Consequently the actual interior width is the sum of the two remaining
clock distances, the input length, and two fixed buffer cells.
-/

@[expose] public section

namespace TuranUniversality.Computation.PositionTrack

theorem mark_pre_count {n : ℕ} (j : Fin n) : (List.ofFn (mark j)).count Mark.pre = j.val := by
  rw [mark_word]
  simp [List.count_replicate]

end TuranUniversality.Computation.PositionTrack

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem initial_clock_head_next_start {a b : State Γ Λ} {st d}
    (ha : a.phase = .initial) (hl : a.label = .cell st d)
    (hc : a.tracks.leftClock = .head) (h : InitialClockPair a b) : LocalSystem.IsStart b.label := by
  have hi := h ha
  rw [hl] at hi
  cases st <;> cases hb : b.label with
  | leftWall => simp_all
  | rightWall => simp_all
  | cell st' d' => cases st' <;> simp_all [LocalSystem.IsStart]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

theorem initial_work_map (hp : F.phase = .initial) :
    List.ofFn (F.track Tracks.work) = (List.ofFn F.projectFrame.toFrame.static).map staticWork := by
  rw [List.map_ofFn]
  congr 1
  funext i
  have h := (F.unary (LocalSystem.centerIndex i)).1
  rw [F.cell_at, F.phase_eq, hp] at h
  exact h.1

theorem initial_right_map (hp : F.phase = .initial) :
    List.ofFn (F.track Tracks.rightClock) =
      (List.ofFn F.projectFrame.toFrame.static).map staticRightClock := by
  rw [List.map_ofFn]
  congr 1
  funext i
  have h := (F.unary (LocalSystem.centerIndex i)).1
  rw [F.cell_at, F.phase_eq, hp] at h
  exact h.2

/-- The source position of the left clock is exactly one cell before the
actual initial machine head. -/
theorem initial_left_before_work (hp : F.phase = .initial) :
    F.workPosition.val = F.leftPosition.val + 1 := by
  let i := F.leftPosition
  have hi := (F.horizontal (⟨i.val + 1, by omega⟩ : Fin (n + 1))).2.2.2.2.2.2.2
  change InitialClockPair (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i)) at hi
  have hstart : LocalSystem.IsStart (F.label (LocalSystem.rightIndex i)).label :=
    initial_clock_head_next_start ((F.phase_eq _).trans hp) (F.cell_at i) F.left_head hi
  have hn : i.val + 1 < n := by
    by_contra hnot
    have heq : LocalSystem.rightIndex i = Fin.last (n + 1) :=
      Fin.ext (by change i.val + 2 = n + 1; omega)
    rw [heq, F.right_wall] at hstart
    exact hstart
  let j : Fin n := ⟨i.val + 1, hn⟩
  have hidx : LocalSystem.rightIndex i = LocalSystem.centerIndex j := rfl
  rw [hidx] at hstart
  have hseed : seed (F.label (LocalSystem.centerIndex j)) = true :=
    (seed_eq_true_iff _).mpr ⟨(F.phase_eq _).trans hp, hstart⟩
  have heq := (F.seed_center_iff hp j).mp hseed
  exact (congrArg Fin.val heq).symm

/-- Counting the finite pre symbols in two actual position words reads the
exact prescribed input distance; no numerical padding is supplied. -/
theorem initial_work_right_positions (input : List Γ) (hp : F.phase = .initial)
    (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static)) :
    F.rightPosition.val = F.workPosition.val + input.length := by
  obtain ⟨k, c, hn, hs⟩ := (StaticInput.valid_iff input _).mp hv
  cases input with
  | nil => exact (hn rfl).elim
  | cons a v =>
    have hw := congrArg (fun l : List Mark => l.count .pre) (F.initial_work_map hp)
    have hr := congrArg (fun l : List Mark => l.count .pre) (F.initial_right_map hp)
    rw [F.work_track, mark_pre_count, hs] at hw
    rw [F.right_track, mark_pre_count, hs] at hr
    simp [StaticInput.inputWord, staticWork, List.map_map, Function.comp_def,
      List.count_replicate] at hw
    simp [StaticInput.inputWord, staticRightClock, List.map_map, Function.comp_def,
      List.count_replicate] at hr
    simp only [List.length_cons]
    omega

/-- The actual wall interval has exactly the two clock distances plus the
prescribed nonempty input and the two delimiter/buffer positions. -/
theorem initial_width_from_clocks (input : List Γ) (hp : F.phase = .initial)
    (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static)) :
    n = F.leftRemaining + F.rightRemaining + input.length + 2 := by
  have hl := F.initial_left_before_work hp
  have hr := F.initial_work_right_positions input hp hv
  have hbound := F.rightPosition.isLt
  simp only [leftRemaining, rightRemaining]
  omega

end Frame

end TuranUniversality.Computation.ClockedLocalSystem
