module

public import TuranUniversality.Computation.ClockedFrameSteps

/-! # Constructive launch and verification for the actual product alphabet -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem windowData_update_terminal {n : ℕ} (M : TM0.Machine Γ Λ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (ht : WindowConfig.Terminal M w) :
    finiteUpdate M (windowData w : FiniteRow n Γ Λ) = windowData w := by
  apply finiteUpdate_fixed_of_terminal
  intro i q hq
  have hj := (windowData_head_iff w hw i).mp (by rw [hq]; simp)
  rw [hj, windowData_at_head w hw] at hq ⊢
  have hqq : w.state = q := Option.some.inj hq
  change M w.state w.head = none at ht
  simpa only [← hqq] using ht

theorem clockEnds_boundaries {m : ℕ} (p : Phase)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (d : Segment (m + 1) Γ Λ)
    (j : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color) (i : Fin (m + 3)) :
    ClockEnds
      (state p s d j 0 (Fin.last m) f ((finRotate (m + 3)).symm i))
      (state p s d j 0 (Fin.last m) f i)
      (state p s d j 0 (Fin.last m) f (finRotate (m + 3) i)) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [ClockEnds, state, hi]
  · by_cases hn : i.val = m + 2
    · have hi : i = Fin.last (m + 2) := Fin.ext hn
      simp [ClockEnds, state, hi]
    · let a : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [hi, LocalSystem.rotate_center, LocalSystem.rotate_symm_center]
      constructor
      · intro h
        change extendMark 0 (LocalSystem.centerIndex a) = .head at h
        rw [extendMark_center, PositionTrack.mark_head_iff] at h
        rw [h]
        change IsLeft (LocalSystem.framedLabel s d 0)
        simp [IsLeft]
      · intro h
        change extendMark (Fin.last m) (LocalSystem.centerIndex a) = .head at h
        rw [extendMark_center, PositionTrack.mark_head_iff] at h
        rw [h]
        change IsRight (LocalSystem.framedLabel s d (Fin.last (m + 2)))
        simp [IsRight]

omit [Inhabited Γ] [Inhabited Λ] in
theorem launchColor_eq_arrayInitial {n : ℕ} (s : Fin n → StaticInput.Symbol Γ)
    (d : Segment n Γ Λ) (i : Fin (n + 2)) :
    launchColor (LocalSystem.framedLabel s d i) = Mazoyer.arrayInitial (n + 1) i := by
  simp only [LocalSystem.framedLabel, Mazoyer.arrayInitial]
  split_ifs <;> rfl

def verificationFrame {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (ht : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color) (hf : ∀ i, f i ≠ .F) :
    Frame M (m + 1) :=
  windowFrame M .verification (by decide) s hs w hw l r f (fun _ => ht) hf

def haltedFrame {m : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (hp : p = .verification ∨ p = .terminal)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (ht : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color) (hf : PhaseColors p f) :
    Frame M (m + 1) :=
  windowFrame M p (by rcases hp with rfl | rfl <;> decide) s hs w hw l r f (fun _ => ht) hf

omit [Inhabited Γ] [Inhabited Λ] in
theorem arrayInitial_nonfire (N : ℕ) (i : Fin (N + 1)) : Mazoyer.arrayInitial N i ≠ .F := by
  unfold Mazoyer.arrayInitial
  split_ifs <;> decide

/-- A truly halted work head and clocks at the two walls launch the actual
finite firing squad.  All wall and cell transition checks are included. -/
theorem launch_fullStep {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (ht : WindowConfig.Terminal M w) :
    (runningFrame M s hs w hw 0 (Fin.last m)).FullStep
      (verificationFrame M s hs w hw ht 0 (Fin.last m) (Mazoyer.arrayInitial (m + 2))
        (arrayInitial_nonfire (m + 2))) := by
  have hreset := ResetProtocol.step_running M (fun i => StaticInput.frozen (s i))
    (windowData w) (Nat.zero_lt_succ m)
  rw [windowData_update_terminal M w hw ht] at hreset
  intro i
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · exact LocalSystem.frameOfRows_evolution M s _ _ hs hreset i
  · right
    exact ⟨rfl, window_headHalted M .running s w hw 0 (Fin.last m) (fun _ => .L) ht i,
      clockEnds_boundaries .running s (windowDynamic .running w hw)
        (WindowWorkMark.position w hw) (fun _ => .L) i,
      rfl, rfl, rfl, rfl, (launchColor_eq_arrayInitial s (windowDynamic .running w hw) i).symm⟩

omit [Inhabited Γ] [Inhabited Λ] in
theorem terminalTag_mark {n : ℕ} (j i : Fin n) :
    terminalTag (PositionTrack.mark j i) = ResetGrammar.resetTag j i := by
  unfold PositionTrack.mark ResetGrammar.resetTag
  split_ifs <;> rfl

theorem window_freezeLabel {n : ℕ} (p : Phase) (hp : p = .verification ∨ p = .terminal)
    (s : Fin n → StaticInput.Symbol Γ) (w : WindowConfig Γ Λ) (hw : w.width = n)
    (i : Fin (n + 2)) :
    LocalSystem.framedLabel s (windowDynamic p w hw) i =
      freezeLabel p (extendMark (WindowWorkMark.position w hw) i)
        (LocalSystem.framedLabel s (windowDynamic .verification w hw) i) := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi, freezeLabel]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi, freezeLabel]
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [hi, LocalSystem.framedLabel_center, LocalSystem.framedLabel_center, extendMark_center]
      rcases hp with rfl | rfl
      · rfl
      · simp [freezeLabel, windowDynamic, decorate, runningRow, terminalTag_mark]

/-- The local color array update produces the next actual verification or
terminal frame.  No product-transition correctness premise is supplied. -/
theorem verification_fullStep {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (ht : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color) (hf : ∀ i, f i ≠ .F)
    (p : Phase) (hp : p = .verification ∨ p = .terminal)
    (f' : Fin (m + 3) → Mazoyer.Color) (hf' : PhaseColors p f')
    (hupdate : f' = Mazoyer.arrayUpdate f) :
    (verificationFrame M s hs w hw ht l r f hf).FullStep
      (haltedFrame M p hp s hs w hw ht l r f' hf') := by
  have hfixed := windowData_update_terminal M w hw ht
  have hreset : ResetProtocol.Step M (fun i => StaticInput.frozen (s i))
      (windowDynamic .verification w hw) (windowDynamic p w hw) := by
    rcases hp with rfl | rfl
    · have h := ResetProtocol.step_running M (fun i => StaticInput.frozen (s i))
        (windowData w) (Nat.zero_lt_succ m)
      rw [hfixed] at h
      exact h
    · exact ResetProtocol.step_to_reset M _ (windowData w) (Nat.zero_lt_succ m)
        (windowDynamic_admissible M .terminal w hw (fun _ => ht))
        (decorate_reset _ _) hfixed.symm
  intro i
  have hfire := (verificationFrame M s hs w hw ht l r f hf).fireNext_eq i
  change fireNext _ _ _ = Mazoyer.arrayUpdate f i at hfire
  rw [← hupdate] at hfire
  refine ⟨⟨?_, LocalSystem.frameOfRows_evolution M s _ _ hs hreset i⟩, ?_⟩
  · rcases hp with rfl | rfl <;> trivial
  · refine ⟨?_, window_freezeLabel p hp s w hw i, rfl, rfl, rfl, hfire.symm⟩
    change p = if fireNext _ _ _ = .F then .terminal else .verification
    rw [hfire]
    rcases hp with rfl | rfl
    · exact (ite_eq_right (hf' i)).symm
    · exact (ite_eq_left (hf' i)).symm

end TuranUniversality.Computation.ClockedFrameConstruction
