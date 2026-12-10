module

public import TuranUniversality.Computation.ClockedInputPositions
public import TuranUniversality.Computation.ClockedDeterminism

/-! # Actual initial wall frames are fixed by the input and clock distances -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

theorem initial_static_canonical (input : List Γ) (k : ℕ) (hp : F.phase = .initial)
    (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static))
    (hl : F.leftRemaining = k) (hr : F.rightRemaining = k) :
    List.ofFn F.projectFrame.toFrame.static = List.replicate (k + 1) .before ++
      StaticInput.inputWord input ++ .finish :: List.replicate k .after := by
  obtain ⟨l, r, hn, hs⟩ := (StaticInput.valid_iff input _).mp hv
  cases input with
  | nil => exact (hn rfl).elim
  | cons a v =>
    have hw := congrArg (fun w : List Mark => w.count .pre) (F.initial_work_map hp)
    rw [F.work_track, mark_pre_count, hs] at hw
    simp [StaticInput.inputWord, staticWork, List.map_map, Function.comp_def, List.count_replicate] at hw
    have hleft := F.initial_left_before_work hp
    change F.leftPosition.val = k at hl
    have hpad : l = k + 1 := by omega
    have hwidth := F.initial_width_from_clocks (a :: v) hp hv
    change n = F.leftPosition.val + F.rightRemaining + (a :: v).length + 2 at hwidth
    rw [hl, hr] at hwidth
    have hlen := congrArg List.length hs
    simp only [List.length_ofFn, List.length_append, List.length_replicate,
      StaticInput.inputWord, List.length_cons, List.length_map] at hlen
    have hafter : r = k := by simp only [List.length_cons] at hwidth; omega
    simpa only [hpad, hafter] using hs

/-- Fixing the actual static word fixes every initial field, including all
three local position records and their unique inactive firing-squad colors. -/
theorem initial_unique (G : Frame M n) (hp : F.phase = .initial) (hq : G.phase = .initial)
    (hs : F.projectFrame.toFrame.static = G.projectFrame.toFrame.static) : F = G := by
  have hw : F.track Tracks.work = G.track Tracks.work := by
    apply List.ofFn_inj.mp
    rw [F.initial_work_map hp, G.initial_work_map hq, hs]
  have hr : F.track Tracks.rightClock = G.track Tracks.rightClock := by
    apply List.ofFn_inj.mp
    rw [F.initial_right_map hp, G.initial_right_map hq, hs]
  have hwork : F.workPosition = G.workPosition :=
    mark_injective (F.work_track.symm.trans (hw.trans G.work_track))
  have hleft : F.leftPosition = G.leftPosition := by
    have hf := F.initial_left_before_work hp
    have hg := G.initial_left_before_work hq
    have hval := congrArg Fin.val hwork
    apply Fin.ext
    omega
  have hl : F.track Tracks.leftClock = G.track Tracks.leftClock := by
    rw [F.left_track, G.left_track, hleft]
  have hd : F.projectFrame.toFrame.dynamic = G.projectFrame.toFrame.dynamic :=
    (F.projectFrame.initial_dynamic (by simp [project_phase, hp, coarse])).trans
      (G.projectFrame.initial_dynamic (by simp [project_phase, hq, coarse])).symm
  apply eq_of_labels
  funext i
  apply State.ext
  · rw [F.phase_eq, G.phase_eq, hp, hq]
  · exact label_eq_of_data F G hs hd i
  · have hff : (F.label i).tracks.fire = .L := by
      have h := (F.unary i).2
      rw [F.phase_eq, hp] at h
      exact h
    have hgf : (G.label i).tracks.fire = .L := by
      have h := (G.unary i).2
      rw [G.phase_eq, hq] at h
      exact h
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0
      subst i
      have hfu := (F.unary 0).1
      have hgu := (G.unary 0).1
      rw [F.left_wall] at hfu
      rw [G.left_wall] at hgu
      exact Tracks.ext (hfu.1.trans hgu.1.symm) (hfu.2.1.trans hgu.2.1.symm)
        (hfu.2.2.trans hgu.2.2.symm) (hff.trans hgf.symm)
    · by_cases hn : i.val = n + 1
      · have hi : i = Fin.last (n + 1) := Fin.ext hn
        subst i
        have hfu := (F.unary (Fin.last (n + 1))).1
        have hgu := (G.unary (Fin.last (n + 1))).1
        rw [F.right_wall] at hfu
        rw [G.right_wall] at hgu
        exact Tracks.ext (hfu.1.trans hgu.1.symm) (hfu.2.1.trans hgu.2.1.symm)
          (hfu.2.2.trans hgu.2.2.symm) (hff.trans hgf.symm)
      · let j : Fin n := ⟨i.val - 1, by omega⟩
        have hi : i = LocalSystem.centerIndex j :=
          Fin.ext (by change i.val = i.val - 1 + 1; omega)
        rw [hi] at hff hgf ⊢
        exact Tracks.ext (congrFun hw j) (congrFun hl j) (congrFun hr j) (hff.trans hgf.symm)

end Frame

end TuranUniversality.Computation.ClockedLocalSystem
