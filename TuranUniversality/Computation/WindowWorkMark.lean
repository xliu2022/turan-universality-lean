module

public import TuranUniversality.Computation.ClockedFrameCodec

@[expose] public section

/-! # The actual work-head marker follows every bounded machine step

The finite position mark is checked against the literal `workMarkNext`
rule of the product alphabet. Neighbors use the existing blank exterior of
`windowRow`, so both boundary cells are covered by the same statement.
-/

namespace TuranUniversality.Computation.WindowWorkMark

open Turing Cellular ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def position {n : ℕ} (w : WindowConfig Γ Λ) (hw : w.width = n) : Fin n :=
  ⟨w.left.length, by simp only [WindowConfig.width] at hw; omega⟩

def Motion (w w' : WindowConfig Γ Λ) : TM0.Stmt Γ → Prop
  | .write _ => w'.left.length = w.left.length
  | .move .left => w'.left.length + 1 = w.left.length
  | .move .right => w'.left.length = w.left.length + 1

omit [Inhabited Γ] in
theorem step_motion (M : TM0.Machine Γ Λ) {w w' : WindowConfig Γ Λ}
    (hs : WindowConfig.step M w = some w') :
    ∃ q s, M w.state w.head = some (q, s) ∧ Motion w w' s := by
  rcases w with ⟨q, l, a, r⟩
  cases hm : M q a with
  | none => simp [WindowConfig.step, hm] at hs
  | some p =>
      rcases p with ⟨q', s⟩
      refine ⟨q', s, rfl, ?_⟩
      cases s with
      | write b =>
          simp [WindowConfig.step, hm] at hs
          subst w'
          rfl
      | move d =>
          cases d with
          | left =>
              cases l with
              | nil => simp [WindowConfig.step, hm] at hs
              | cons b l =>
                  simp [WindowConfig.step, hm] at hs
                  subst w'
                  rfl
          | right =>
              cases r with
              | nil => simp [WindowConfig.step, hm] at hs
              | cons b r =>
                  simp [WindowConfig.step, hm] at hs
                  subst w'
                  rfl

def cellMarkNext (M : TM0.Machine Γ Λ) (l a r : Cell Γ Λ) (m : PositionTrack.Mark) :
    PositionTrack.Mark :=
  if (localRule M l a r).2.isSome then .head
  else if m = .head then
    match a.2 with
    | some q => match M q a.1 with
      | some (_, .move .left) => .post
      | _ => .pre
    | none => .pre
  else m

theorem cellMarkNext_window_step (M : TM0.Machine Γ Λ) {n : ℕ}
    {w w' : WindowConfig Γ Λ} (hw : w.width = n)
    (hs : WindowConfig.step M w = some w') (i : Fin n) :
    cellMarkNext M (windowRow w (i - 1)) (windowRow w i) (windowRow w (i + 1))
      (PositionTrack.mark (position w hw) i) =
        PositionTrack.mark (position w' ((WindowConfig.width_step M hs).trans hw)) i := by
  have hu : localRule M (windowRow w (i - 1)) (windowRow w i) (windowRow w (i + 1)) =
      windowRow w' i := congrFun (update_window_step M hs) (i : ℤ)
  obtain ⟨q, action, hm, hmotion⟩ := step_motion M hs
  by_cases hnew : i.val = w'.left.length
  · rw [cellMarkNext, hu]
    simp [windowRow, row, PositionTrack.mark, position, hnew]
  · have hnewZ : (i : ℤ) ≠ w'.left.length := by exact_mod_cast hnew
    have hn : (windowRow w' (i : ℤ)).2.isSome = false := by simp [windowRow, row, hnewZ]
    rw [cellMarkNext, hu, hn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hold : i.val = w.left.length
    · have holdZ : (i : ℤ) = w.left.length := by exact_mod_cast hold
      have hmark : PositionTrack.mark (position w hw) i = .head :=
        (PositionTrack.mark_head_iff _ _).mpr (Fin.ext hold)
      rw [hmark, ite_eq_left rfl, holdZ, WindowRowCodec.windowRow_head]
      simp only [hm]
      cases action with
      | write b =>
          change w'.left.length = w.left.length at hmotion
          exact (hnew (hold.trans hmotion.symm)).elim
      | move d =>
          cases d with
          | left =>
              change w'.left.length + 1 = w.left.length at hmotion
              simp [PositionTrack.mark, position, show ¬ i.val < w'.left.length by omega, hnew]
          | right =>
              change w'.left.length = w.left.length + 1 at hmotion
              simp [PositionTrack.mark, position, show i.val < w'.left.length by omega]
    · have hmark : PositionTrack.mark (position w hw) i ≠ .head := by
        intro he
        exact hold (congrArg Fin.val ((PositionTrack.mark_head_iff _ _).mp he))
      rw [ite_eq_right hmark]
      have hnear : w'.left.length ≤ w.left.length + 1 ∧ w.left.length ≤ w'.left.length + 1 := by
        cases action with
        | write b => change w'.left.length = w.left.length at hmotion; omega
        | move d => cases d <;> simp only [Motion] at hmotion <;> omega
      simp only [PositionTrack.mark, position]
      split_ifs <;> simp_all <;> omega

/-- The theorem uses the literal product rule, with actual old neighboring
machine cells and the uniquely positioned source work mark. -/
theorem workMarkNext_window_step (M : TM0.Machine Γ Λ) {n : ℕ}
    {w w' : WindowConfig Γ Λ} (hw : w.width = n)
    (hs : WindowConfig.step M w = some w') (i : Fin n)
    (l a r : ClockedLocalSystem.State Γ Λ)
    (hl : workCell l = windowRow w (i - 1))
    (ha : workCell a = windowRow w i)
    (hr : workCell r = windowRow w (i + 1))
    (hmark : a.tracks.work = PositionTrack.mark (position w hw) i) :
    workMarkNext M l a r =
      PositionTrack.mark (position w' ((WindowConfig.width_step M hs).trans hw)) i := by
  change cellMarkNext M (workCell l) (workCell a) (workCell r) a.tracks.work = _
  rw [hl, ha, hr, hmark]
  exact cellMarkNext_window_step M hw hs i

/-- The finite machine cells themselves also obey the exact local update. -/
theorem finiteUpdate_window_step (M : TM0.Machine Γ Λ) {n : ℕ}
    {w w' : WindowConfig Γ Λ} (hw : w.width = n)
    (hs : WindowConfig.step M w = some w') :
    finiteUpdate M (restrict n (windowRow w)) = restrict n (windowRow w') := by
  unfold finiteUpdate
  have hsupport : Supported n (windowRow w) := by rw [← hw]; exact windowRow_supported w
  rw [extend_restrict hsupport, update_window_step M hs]

end TuranUniversality.Computation.WindowWorkMark
