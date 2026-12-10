module

public import TuranUniversality.Computation.ClockedVerification

/-!
# Actual finite clock positions implement the two numeric countdowns

Both numbers are read from the finite local pre/head/post tracks.  Every
running edge moves them by exactly one, and verification entry forces both
remaining distances to zero.  The statements concern actual frame labels.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

theorem fullStep_interior {G : Frame M n} (h : F.FullStep G) (i : Fin n) :
    Evolution M (F.label (LocalSystem.leftIndex i)) (F.label (LocalSystem.centerIndex i))
      (F.label (LocalSystem.rightIndex i)) (G.label (LocalSystem.centerIndex i)) := by
  simpa only [LocalSystem.rotate_center, LocalSystem.rotate_symm_center] using h (LocalSystem.centerIndex i)

theorem track_left_neighbor (pick : Tracks → Mark) (hw : pick (F.label 0).tracks = .pre) (i : Fin n) :
    pick (F.label (LocalSystem.leftIndex i)).tracks =
      if _hi : i.val = 0 then .pre else F.track pick ⟨i.val - 1, by omega⟩ := by
  by_cases hi : i.val = 0
  · have heq : LocalSystem.leftIndex i = 0 := Fin.ext hi
    simp only [heq, hi, dite_true, hw]
  · have heq : LocalSystem.leftIndex i = LocalSystem.centerIndex (⟨i.val - 1, by omega⟩ : Fin n) := by
      apply Fin.ext
      simp only [LocalSystem.leftIndex, LocalSystem.centerIndex]
      omega
    simp only [hi, dite_false, heq, track]

theorem track_right_neighbor (pick : Tracks → Mark)
    (hw : pick (F.label (Fin.last (n + 1))).tracks = .post) (i : Fin n) :
    pick (F.label (LocalSystem.rightIndex i)).tracks =
      if hi : i.val + 1 < n then F.track pick ⟨i.val + 1, hi⟩ else .post := by
  by_cases hi : i.val + 1 < n
  · have heq : LocalSystem.rightIndex i = LocalSystem.centerIndex (⟨i.val + 1, hi⟩ : Fin n) := rfl
    simp only [hi, dite_true, heq, track]
  · have heq : LocalSystem.rightIndex i = Fin.last (n + 1) := by
      apply Fin.ext
      simp only [LocalSystem.rightIndex, Fin.val_last]
      omega
    simp only [hi, dite_false, heq, hw]

theorem left_wall_clock : (F.label 0).tracks.rightClock = .pre := by
  have h := (F.unary 0).1
  rw [F.left_wall] at h
  exact h.2.2

theorem right_wall_clock : (F.label (Fin.last (n + 1))).tracks.leftClock = .post := by
  have h := (F.unary (Fin.last (n + 1))).1
  rw [F.right_wall] at h
  exact h.2.1

/-- Every actual running successor is the literal one-cell left shift of
its full left-clock position word. -/
theorem left_track_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) : G.track Tracks.leftClock = leftUpdate (F.track Tracks.leftClock) := by
  funext i
  have he := (F.fullStep_interior h i).2
  have hip := (F.phase_eq (LocalSystem.centerIndex i)).trans hp
  have hiq := (G.phase_eq (LocalSystem.centerIndex i)).trans hq
  simp only [AuxiliaryEvolution, hip] at he
  rcases he with he | he
  · have hclock := he.2.2.2.1
    rw [F.cell_at] at hclock
    change G.track Tracks.leftClock i = _ at hclock
    rw [F.track_right_neighbor Tracks.leftClock F.right_wall_clock i] at hclock
    exact hclock
  · have hh := he.1
    rw [hiq] at hh
    cases hh

theorem right_track_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) : G.track Tracks.rightClock = rightUpdate (F.track Tracks.rightClock) := by
  funext i
  have he := (F.fullStep_interior h i).2
  have hip := (F.phase_eq (LocalSystem.centerIndex i)).trans hp
  have hiq := (G.phase_eq (LocalSystem.centerIndex i)).trans hq
  simp only [AuxiliaryEvolution, hip] at he
  rcases he with he | he
  · have hclock := he.2.2.2.2.1
    rw [F.cell_at] at hclock
    change G.track Tracks.rightClock i = _ at hclock
    rw [F.track_left_neighbor Tracks.rightClock F.left_wall_clock i] at hclock
    exact hclock
  · have hh := he.1
    rw [hiq] at hh
    cases hh

theorem left_position_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) : F.leftPosition.val = G.leftPosition.val + 1 := by
  have he := congrFun (F.left_track_step hp hq h) G.leftPosition
  rw [F.left_track, G.left_track] at he
  have hh : leftUpdate (mark F.leftPosition) G.leftPosition = .head :=
    he.symm.trans ((mark_head_iff _ _).mpr rfl)
  exact (leftUpdate_head_iff _ _).mp hh

theorem right_position_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) : G.rightPosition.val = F.rightPosition.val + 1 := by
  have he := congrFun (F.right_track_step hp hq h) G.rightPosition
  rw [F.right_track, G.right_track] at he
  have hh : rightUpdate (mark F.rightPosition) G.rightPosition = .head :=
    he.symm.trans ((mark_head_iff _ _).mpr rfl)
  exact (rightUpdate_head_iff _ _).mp hh

noncomputable def leftRemaining : ℕ := F.leftPosition.val
noncomputable def rightRemaining : ℕ := n - 1 - F.rightPosition.val

theorem remaining_step {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .running)
    (h : F.FullStep G) :
    F.leftRemaining = G.leftRemaining + 1 ∧ F.rightRemaining = G.rightRemaining + 1 := by
  have hl := F.left_position_step hp hq h
  have hr := F.right_position_step hp hq h
  have hlt := G.rightPosition.isLt
  constructor
  · exact hl
  · simp only [rightRemaining]
    omega

/-- Actual endpoint checks at the two uniquely decoded heads force exactly
zero distance to both walls before the first verification transition. -/
theorem verification_clock_ends {G : Frame M n} (hp : F.phase = .running)
    (hq : G.phase = .verification) (h : F.FullStep G) :
    F.leftRemaining = 0 ∧ F.rightRemaining = 0 := by
  have ends (i : Fin n) : ClockEnds (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i)) := by
    have he := (F.fullStep_interior h i).2
    have hip := (F.phase_eq (LocalSystem.centerIndex i)).trans hp
    have hiq := (G.phase_eq (LocalSystem.centerIndex i)).trans hq
    simp only [AuxiliaryEvolution, hip] at he
    rcases he with he | he
    · have hh := he.1
      rw [hiq] at hh
      cases hh
    · exact he.2.2.1
  have hl := (ends F.leftPosition).1 F.left_head
  have hr := (ends F.rightPosition).2 F.right_head
  have hll : (F.label (LocalSystem.leftIndex F.leftPosition)).label = .leftWall := by
    cases hlabel : (F.label (LocalSystem.leftIndex F.leftPosition)).label <;> simp_all [IsLeft]
  have hrr : (F.label (LocalSystem.rightIndex F.rightPosition)).label = .rightWall := by
    cases hlabel : (F.label (LocalSystem.rightIndex F.rightPosition)).label <;> simp_all [IsRight]
  have hleft := (F.label_left_iff _).mp hll
  have hright := (F.label_right_iff _).mp hrr
  constructor
  · exact hleft
  · simp only [rightRemaining, LocalSystem.rightIndex] at *
    omega

/-- Initialization preserves each finite clock position word exactly. -/
theorem initial_tracks {G : Frame M n} (hp : F.phase = .initial) (h : F.FullStep G)
    (pick : Tracks → Mark) : G.track pick = F.track pick := by
  funext i
  have he := (F.fullStep_interior h i).2
  have hip := (F.phase_eq (LocalSystem.centerIndex i)).trans hp
  simp only [AuxiliaryEvolution, hip] at he
  exact congrArg pick he.2

theorem initial_positions {G : Frame M n} (hp : F.phase = .initial) (h : F.FullStep G) :
    G.leftPosition = F.leftPosition ∧ G.rightPosition = F.rightPosition := by
  constructor
  · apply mark_injective
    rw [← G.left_track, ← F.left_track]
    exact F.initial_tracks hp h Tracks.leftClock
  · apply mark_injective
    rw [← G.right_track, ← F.right_track]
    exact F.initial_tracks hp h Tracks.rightClock

end Frame

end TuranUniversality.Computation.ClockedLocalSystem
