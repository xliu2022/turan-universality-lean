module

public import TuranUniversality.Computation.ClockedVerificationConstruction

/-! # The actual initialization frame and its first transition -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem mark_pre_iff {n : ℕ} (j i : Fin n) :
    PositionTrack.mark j i = .pre ↔ i.val < j.val := by
  simp only [PositionTrack.mark]
  split_ifs <;> simp_all

omit [Inhabited Γ] [Inhabited Λ] in
theorem mark_post_iff {n : ℕ} (j i : Fin n) :
    PositionTrack.mark j i = .post ↔ j.val < i.val := by
  simp only [PositionTrack.mark]
  split_ifs <;> simp_all <;> omega

theorem initial_clockPair {m : ℕ} (s : Fin (m + 1) → StaticInput.Symbol Γ)
    (hs : StaticInput.Accepted (List.ofFn s)) (j l r : Fin (m + 1))
    (hj : j.val = l.val + 1) (hwork : ∀ i, staticWork (s i) = PositionTrack.mark j i)
    (i : Fin (m + 2)) :
    InitialClockPair (state .initial s (initialRow (Λ := Λ) (m + 1)) j l r (fun _ => .L) i.castSucc)
      (state .initial s (initialRow (Λ := Λ) (m + 1)) j l r (fun _ => .L) i.succ) := by
  intro _
  have hchecks := (StaticInput.accepted_ofFn_iff s).mp hs
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    have hw := hwork 0
    have hj0 : (0 : Fin (m + 1)).val < j.val := by simp only [Fin.val_zero]; omega
    rw [(mark_pre_iff j 0).mpr hj0] at hw
    have hs0 : s 0 = .before := by cases h : s 0 <;> simp_all [staticWork]
    change (match LocalSystem.framedLabel s (initialRow (Λ := Λ) (m + 1)) 0,
      LocalSystem.framedLabel s (initialRow (Λ := Λ) (m + 1)) (LocalSystem.centerIndex 0) with
      | .leftWall, .cell .before _ => True
      | .leftWall, _ => False
      | .cell .before _, .cell (.start _) _ => _
      | .cell .before _, .cell .before _ => _
      | .cell .before _, _ => False
      | .cell _ _, _ => _
      | .rightWall, _ => True)
    simp [hs0]
  · by_cases hn : i.val = m + 1
    · have hi : i = Fin.last (m + 1) := Fin.ext hn
      subst i
      have hl : l.val < (Fin.last m).val := by have := j.isLt; simp only [Fin.val_last]; omega
      have hp := (mark_post_iff l (Fin.last m)).mpr hl
      have hep : extendMark l (Fin.last (m + 1)).castSucc = .post := by
        change extendMark l (LocalSystem.centerIndex (Fin.last m)) = .post
        rw [extendMark_center]
        exact hp
      have he := hchecks.2.2
      change (match LocalSystem.framedLabel s (initialRow (Λ := Λ) (m + 1))
        (LocalSystem.centerIndex (Fin.last m)), LocalSystem.framedLabel s (initialRow (Λ := Λ) (m + 1))
        (Fin.last (m + 2)) with
        | .leftWall, .cell .before _ => True
        | .leftWall, _ => False
        | .cell .before _, .cell (.start _) _ => _
        | .cell .before _, .cell .before _ => _
        | .cell .before _, _ => False
        | .cell _ _, _ => _
        | .rightWall, _ => True)
      rw [LocalSystem.framedLabel_center, LocalSystem.framedLabel_last]
      cases hv : s (Fin.last m) <;> simp_all [StaticInput.Ends, state]
    · let a : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      let b : Fin (m + 1) := ⟨i.val, by omega⟩
      have ha : i.castSucc = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a, Fin.val_castSucc]
        omega
      have hb : i.succ = LocalSystem.centerIndex b := rfl
      have hab : a.val + 1 = b.val := by dsimp [a, b]; omega
      have hadj : StaticInput.Adjacent (s a) (s b) := by
        simpa only [a, b, show i.val - 1 + 1 = i.val by omega] using
          hchecks.2.1 (i.val - 1) (by omega)
      have hwa := hwork a
      have hwb := hwork b
      rw [ha, hb]
      simp only [state, LocalSystem.framedLabel_center, extendMark_center]
      cases ha' : s a
      case before =>
        cases hb' : s b with
        | before =>
            have hpre : b.val < j.val := (mark_pre_iff j b).mp
              (by simpa only [hb', staticWork] using hwb.symm)
            exact (mark_pre_iff l a).mpr (by omega)
        | start x =>
            have hhead : b = j := (PositionTrack.mark_head_iff j b).mp
              (by simpa only [hb', staticWork] using hwb.symm)
            apply (PositionTrack.mark_head_iff l a).mpr
            apply Fin.ext
            have he := congrArg Fin.val hhead
            omega
        | input x => simp only [ha', hb', StaticInput.Adjacent] at hadj
        | finish => simp only [ha', hb', StaticInput.Adjacent] at hadj
        | after => simp only [ha', hb', StaticInput.Adjacent] at hadj
      all_goals
        have hnot : ¬ a.val < j.val := by
          intro hlt
          rw [(mark_pre_iff j a).mpr hlt] at hwa
          simp only [ha', staticWork] at hwa
          cases hwa
        exact (mark_post_iff l a).mpr (by omega)

theorem initial_unary {n : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin n → StaticInput.Symbol Γ) (j l r : Fin n)
    (hwork : ∀ i, staticWork (s i) = PositionTrack.mark j i)
    (hright : ∀ i, staticRightClock (s i) = PositionTrack.mark r i) (i : Fin (n + 2)) :
    Unary M (state .initial s (initialRow (Λ := Λ) n) j l r (fun _ => .L) i) := by
  constructor
  · unfold state
    simp only [LocalSystem.framedLabel, extendMark]
    split_ifs
    · simp
    · simp
    · exact ⟨(hwork _).symm, (hright _).symm⟩
  · rfl

omit [Inhabited Λ] in
theorem initial_consistent {n : ℕ} (s : Fin n → StaticInput.Symbol Γ) (j l r : Fin n)
    (i : Fin (n + 2)) :
    CausalLocalSystem.Consistent (project (state .initial s (initialRow (Λ := Λ) n) j l r (fun _ => .L) i)) := by
  unfold state project
  simp only [LocalSystem.framedLabel]
  split_ifs <;> trivial

def initialFrame {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (j l r : Fin (m + 1)) (hj : j.val = l.val + 1)
    (hwork : ∀ i, staticWork (s i) = PositionTrack.mark j i)
    (hright : ∀ i, staticRightClock (s i) = PositionTrack.mark r i) : Frame M (m + 1) :=
  frameOfRows M .initial s (initialRow (Λ := Λ) (m + 1)) j l r (fun _ => .L) hs
    (initial_admissible M (Nat.zero_lt_succ m)) (initial_consistent s j l r)
    (initial_unary M s j l r hwork hright) (initial_clockPair s hs j l r hj hwork)

@[simp] theorem initialFrame_phase {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (j l r : Fin (m + 1)) (hj : j.val = l.val + 1)
    (hwork : ∀ i, staticWork (s i) = PositionTrack.mark j i)
    (hright : ∀ i, staticRightClock (s i) = PositionTrack.mark r i) :
    (initialFrame M s hs j l r hj hwork hright).phase = .initial := rfl

/-- Initialization copies precisely the supplied static letters into the
actual work row, while retaining all three initial position tracks. -/
theorem initial_fullStep {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (j l r : Fin (m + 1))
    (hj : j.val = l.val + 1) (hwork : ∀ i, staticWork (s i) = PositionTrack.mark j i)
    (hright : ∀ i, staticRightClock (s i) = PositionTrack.mark r i)
    (hjw : j = WindowWorkMark.position w hw)
    (hfrozen : (fun i => StaticInput.frozen (s i)) = windowData w) :
    (initialFrame M s hs j l r hj hwork hright).FullStep (runningFrame M s hs w hw l r) := by
  have hreset := ResetProtocol.step_initial M (fun i => StaticInput.frozen (s i))
    (Nat.zero_lt_succ m)
  have htarget := congrArg runningRow hfrozen
  rw [htarget] at hreset
  intro i
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · exact LocalSystem.frameOfRows_evolution M s _ _ hs hreset i
  · subst j
    exact ⟨rfl, rfl⟩

end TuranUniversality.Computation.ClockedFrameConstruction
