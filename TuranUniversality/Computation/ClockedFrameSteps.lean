module

public import TuranUniversality.Computation.ClockedFrameConstruction

/-! # Actual product transitions of bounded machine frames -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem extendMark_left {n : ℕ} (j i : Fin n) :
    extendMark j (LocalSystem.leftIndex i) =
      if _h : i.val = 0 then .pre else PositionTrack.mark j ⟨i.val - 1, by omega⟩ := by
  by_cases h : i.val = 0
  · have he : LocalSystem.leftIndex i = 0 := Fin.ext h
    simp only [he, extendMark_zero, h, dite_true]
  · have he : LocalSystem.leftIndex i = LocalSystem.centerIndex ⟨i.val - 1, by omega⟩ := by
      apply Fin.ext
      simp only [LocalSystem.leftIndex, LocalSystem.centerIndex]
      omega
    rw [he, extendMark_center]
    simp only [h, dite_false]

omit [Inhabited Γ] [Inhabited Λ] in
theorem extendMark_right {n : ℕ} (j i : Fin n) :
    extendMark j (LocalSystem.rightIndex i) =
      if h : i.val + 1 < n then PositionTrack.mark j ⟨i.val + 1, h⟩ else .post := by
  by_cases h : i.val + 1 < n
  · have he : LocalSystem.rightIndex i = LocalSystem.centerIndex ⟨i.val + 1, h⟩ := rfl
    simp only [he, extendMark_center, h, dite_true]
  · have he : LocalSystem.rightIndex i = Fin.last (n + 1) := by
      apply Fin.ext
      simp only [LocalSystem.rightIndex, Fin.val_last]
      omega
    simp only [he, extendMark_last, h, dite_false]

omit [Inhabited Γ] [Inhabited Λ] in
theorem leftMark_update {n : ℕ} (j k : Fin n) (h : j.val = k.val + 1) (i : Fin n) :
    extendMark k (LocalSystem.centerIndex i) =
      PositionTrack.leftLocal (extendMark j (LocalSystem.centerIndex i))
        (extendMark j (LocalSystem.rightIndex i)) := by
  rw [extendMark_center, extendMark_center, extendMark_right]
  exact (congrFun (PositionTrack.leftUpdate_mark j k h) i).symm

omit [Inhabited Γ] [Inhabited Λ] in
theorem rightMark_update {n : ℕ} (j k : Fin n) (h : k.val = j.val + 1) (i : Fin n) :
    extendMark k (LocalSystem.centerIndex i) =
      PositionTrack.rightLocal (extendMark j (LocalSystem.leftIndex i))
        (extendMark j (LocalSystem.centerIndex i)) := by
  rw [extendMark_center, extendMark_left, extendMark_center]
  exact (congrFun (PositionTrack.rightUpdate_mark j k h) i).symm

theorem window_workCell {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (l r : Fin n)
    (f : Fin (n + 2) → Mazoyer.Color) (i : Fin (n + 2)) :
    workCell (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i) =
      windowRow w ((i : ℤ) - 1) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    change workCell (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw)
      l r f 0) = windowRow w (-1)
    rw [windowRow_outside w (-1) (by simp [InBounds])]
    rfl
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      subst i
      have he : ((Fin.last (n + 1) : Fin (n + 2)) : ℤ) - 1 = n := by simp
      rw [he, windowRow_outside w n (by simp [InBounds, hw])]
      simp only [workCell, state, LocalSystem.framedLabel_last, LocalSystem.dynamicPart]
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex j := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, j]
        omega
      rw [hi]
      have he : ((LocalSystem.centerIndex j : Fin (n + 2)) : ℤ) - 1 = (j : ℤ) := by
        simp [LocalSystem.centerIndex]
      rw [he]
      simp only [workCell, state, LocalSystem.framedLabel_center, LocalSystem.dynamicPart,
        windowDynamic_data, windowData, restrict]

theorem window_workCell_left {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (l r : Fin n)
    (f : Fin (n + 2) → Mazoyer.Color) (i : Fin n) :
    workCell (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f
      (LocalSystem.leftIndex i)) = windowRow w (i - 1) :=
  window_workCell p s w hw l r f _

theorem window_workCell_center {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (l r : Fin n)
    (f : Fin (n + 2) → Mazoyer.Color) (i : Fin n) :
    workCell (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f
      (LocalSystem.centerIndex i)) = windowRow w i := by
  simp only [workCell, state, LocalSystem.framedLabel_center, LocalSystem.dynamicPart,
    windowDynamic_data, windowData, restrict]

theorem window_workCell_right {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (l r : Fin n)
    (f : Fin (n + 2) → Mazoyer.Color) (i : Fin n) :
    workCell (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f
      (LocalSystem.rightIndex i)) = windowRow w (i + 1) := by
  rw [window_workCell]
  congr 1
  change ((i.val + 2 : ℕ) : ℤ) - 1 = (i.val : ℤ) + 1
  omega

theorem window_headRunning {n : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (s : Fin n → StaticInput.Symbol Γ) (w : WindowConfig Γ Λ) (hw : w.width = n)
    (l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color)
    (ht : ¬ WindowConfig.Terminal M w) (i : Fin (n + 2)) :
    HeadRunning M (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i) := by
  intro q hq
  rw [window_workCell] at hq ⊢
  have hi : (i : ℤ) - 1 = w.left.length := by
    by_contra h
    simp [windowRow, row, h] at hq
  rw [hi, WindowRowCodec.windowRow_head] at hq ⊢
  have hqq : w.state = q := Option.some.inj hq
  change M w.state w.head ≠ none at ht
  simpa only [← hqq] using ht

theorem leftMark_next {n : ℕ} (s : Fin n → StaticInput.Symbol Γ)
    (d : Segment n Γ Λ) (j k : Fin n) (h : j.val = k.val + 1)
    (i : Fin (n + 2)) :
    extendMark k i = match LocalSystem.framedLabel s d i with
      | .leftWall => .pre | .rightWall => .post
      | _ => PositionTrack.leftLocal (extendMark j i)
        (extendMark j (finRotate (n + 2) i)) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi]
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [hi, LocalSystem.framedLabel_center, LocalSystem.rotate_center]
      exact leftMark_update j k h a

theorem rightMark_next {n : ℕ} (s : Fin n → StaticInput.Symbol Γ)
    (d : Segment n Γ Λ) (j k : Fin n) (h : k.val = j.val + 1)
    (i : Fin (n + 2)) :
    extendMark k i = match LocalSystem.framedLabel s d i with
      | .leftWall => .pre | .rightWall => .post
      | _ => PositionTrack.rightLocal (extendMark j ((finRotate (n + 2)).symm i))
        (extendMark j i) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi]
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [hi, LocalSystem.framedLabel_center, LocalSystem.rotate_symm_center]
      exact rightMark_update j k h a

theorem workMark_next {n : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (s : Fin n → StaticInput.Symbol Γ) (w w' : WindowConfig Γ Λ)
    (hw : w.width = n) (hw' : w'.width = n) (l r : Fin n)
    (f : Fin (n + 2) → Mazoyer.Color) (hs : WindowConfig.step M w = some w')
    (i : Fin (n + 2)) :
    extendMark (WindowWorkMark.position w' hw') i =
      match LocalSystem.framedLabel s (windowDynamic p w hw) i with
      | .leftWall => .pre | .rightWall => .post
      | _ => workMarkNext M
        (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f
          ((finRotate (n + 2)).symm i))
        (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i)
        (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f
          (finRotate (n + 2) i)) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi]
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [hi, LocalSystem.framedLabel_center, LocalSystem.rotate_center,
        LocalSystem.rotate_symm_center, extendMark_center]
      symm
      exact WindowWorkMark.workMarkNext_window_step M hw hs a _ _ _
        (window_workCell_left p s w hw l r f a)
        (window_workCell_center p s w hw l r f a)
        (window_workCell_right p s w hw l r f a)
        (extendMark_center _ a)

def runningFrame {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (l r : Fin (m + 1)) : Frame M (m + 1) :=
  windowFrame M .running (by decide) s hs w hw l r (fun _ => .L)
    (by rintro (h | h) <;> cases h) (fun _ => rfl)

@[simp] theorem runningFrame_phase {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (l r : Fin (m + 1)) :
    (runningFrame M s hs w hw l r).phase = .running := rfl

/-- Every true bounded machine step, together with the two one-cell clock
moves, satisfies every actual local transition, including both walls. -/
theorem running_fullStep {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w w' : WindowConfig Γ Λ) (hw : w.width = m + 1) (hw' : w'.width = m + 1)
    (l r l' r' : Fin (m + 1)) (hl : l.val = l'.val + 1) (hr : r'.val = r.val + 1)
    (hstep : WindowConfig.step M w = some w') :
    (runningFrame M s hs w hw l r).FullStep (runningFrame M s hs w' hw' l' r') := by
  have hd : finiteUpdate M (windowData w : FiniteRow (m + 1) Γ Λ) = windowData w' :=
    WindowWorkMark.finiteUpdate_window_step M hw hstep
  have hreset := ResetProtocol.step_running M (fun i => StaticInput.frozen (s i))
    (windowData w) (Nat.zero_lt_succ m)
  rw [hd] at hreset
  have hactive : ¬ WindowConfig.Terminal M w := by
    obtain ⟨q, action, hq, _⟩ := WindowWorkMark.step_motion M hstep
    change M w.state w.head ≠ none
    rw [hq]
    simp
  intro i
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · exact LocalSystem.frameOfRows_evolution M s _ _ hs hreset i
  · left
    refine ⟨rfl, window_headRunning M .running s w hw l r (fun _ => .L) hactive i,
      ?_, ?_, ?_, rfl⟩
    · exact workMark_next M .running s w w' hw hw' l r (fun _ => .L) hstep i
    · exact leftMark_next s (windowDynamic .running w hw) l l' hl i
    · exact rightMark_next s (windowDynamic .running w hw) r r' hr i

end TuranUniversality.Computation.ClockedFrameConstruction
