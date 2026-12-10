module

public import TuranUniversality.Computation.WindowWorkMark
public import TuranUniversality.Computation.ClockedVerification

/-!
# Constructing the actual product wall frames

All three position tracks are literal finite marks.  The work cells come
from a bounded TM0 configuration, and the terminal decorations are the
existing reset grammar.  Horizontal legality is proved from these data.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def extendMark {n : ℕ} (j : Fin n) (i : Fin (n + 2)) : PositionTrack.Mark :=
  if h0 : i.val = 0 then .pre
  else if hn : i.val = n + 1 then .post
  else PositionTrack.mark j ⟨i.val - 1, by omega⟩

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem extendMark_zero {n : ℕ} (j : Fin n) : extendMark j 0 = .pre := by
  simp [extendMark]

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem extendMark_last {n : ℕ} (j : Fin n) :
    extendMark j (Fin.last (n + 1)) = .post := by
  simp [extendMark]

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem extendMark_center {n : ℕ} (j i : Fin n) :
    extendMark j (LocalSystem.centerIndex i) = PositionTrack.mark j i := by
  simp [extendMark, LocalSystem.centerIndex, ne_of_lt i.isLt]

def state {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (d : Segment n Γ Λ) (j l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color)
    (i : Fin (n + 2)) : ClockedLocalSystem.State Γ Λ :=
  ⟨p, LocalSystem.framedLabel s d i, ⟨extendMark j i, extendMark l i, extendMark r i, f i⟩⟩

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem state_phase {n : ℕ} (p : Phase) (s : Fin n → StaticInput.Symbol Γ)
    (d : Segment n Γ Λ) (j l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color)
    (i : Fin (n + 2)) : (state p s d j l r f i).phase = p := rfl

theorem trackPair {m : ℕ} (p : Phase) (s : Fin (m + 1) → StaticInput.Symbol Γ)
    (d : Segment (m + 1) Γ Λ) (j l r : Fin (m + 1))
    (f : Fin (m + 3) → Mazoyer.Color) (pick : Tracks → PositionTrack.Mark)
    (k : Fin (m + 1))
    (hp : ∀ i, pick (state p s d j l r f i).tracks = extendMark k i)
    (i : Fin (m + 2)) :
    TrackPair pick (state p s d j l r f i.castSucc) (state p s d j l r f i.succ) := by
  have h := (PositionTrack.accepted_checks_iff (PositionTrack.mark k)).mp
    (PositionTrack.mark_accepted k)
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    change PositionTrack.Starts (pick (state p s d j l r f (LocalSystem.centerIndex 0)).tracks)
    rw [hp, extendMark_center]
    exact h.1
  · by_cases hn : i.val = m + 1
    · have hi : i = Fin.last (m + 1) := Fin.ext hn
      subst i
      change TrackPair pick (state p s d j l r f (LocalSystem.centerIndex (Fin.last m)))
        (state p s d j l r f (Fin.last (m + 2)))
      simp only [TrackPair, state, LocalSystem.framedLabel_center, LocalSystem.framedLabel_last]
      change PositionTrack.Ends (pick (state p s d j l r f
        (LocalSystem.centerIndex (Fin.last m))).tracks)
      rw [hp, extendMark_center]
      exact h.2.2
    · let a : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      let b : Fin (m + 1) := ⟨i.val, by omega⟩
      have ha : i.castSucc = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a, Fin.val_castSucc]
        omega
      have hb : i.succ = LocalSystem.centerIndex b := rfl
      rw [ha, hb]
      simp only [TrackPair, state, LocalSystem.framedLabel_center]
      change PositionTrack.Adjacent (pick (state p s d j l r f
        (LocalSystem.centerIndex a)).tracks) (pick (state p s d j l r f
        (LocalSystem.centerIndex b)).tracks)
      rw [hp, hp, extendMark_center, extendMark_center]
      have hadd : i.val - 1 + 1 = i.val := by omega
      simpa only [a, b, hadd] using h.2.1 (i.val - 1) (by omega)

/-- A low-level constructor whose checks are subsequently discharged for
actual bounded windows and the concrete initialization row. -/
def frameOfRows {m : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (d : Segment (m + 1) Γ Λ)
    (j l r : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color)
    (hs : StaticInput.Accepted (List.ofFn s)) (hd : Admissible M d)
    (hc : ∀ i, CausalLocalSystem.Consistent (project (state p s d j l r f i)))
    (hu : ∀ i, Unary M (state p s d j l r f i))
    (hi : ∀ i : Fin (m + 2), InitialClockPair (state p s d j l r f i.castSucc)
      (state p s d j l r f i.succ)) : Frame M (m + 1) where
  label := state p s d j l r f
  left_wall := LocalSystem.framedLabel_zero s d
  right_wall := LocalSystem.framedLabel_last s d
  interior i := ⟨s i, d i, LocalSystem.framedLabel_center s d i⟩
  horizontal i := ⟨rfl,
    ⟨rfl, hc _, hc _, (LocalSystem.frameOfRows M s d hs hd).horizontal i⟩,
    hu _, hu _, trackPair p s d j l r f Tracks.work j (fun _ => rfl) i,
    trackPair p s d j l r f Tracks.leftClock l (fun _ => rfl) i,
    trackPair p s d j l r f Tracks.rightClock r (fun _ => rfl) i, hi i⟩

def windowData {n : ℕ} (w : WindowConfig Γ Λ) : FiniteRow n Γ Λ :=
  restrict n (windowRow w)

def windowDynamic {n : ℕ} (p : Phase) (w : WindowConfig Γ Λ) (hw : w.width = n) :
    Segment n Γ Λ :=
  if p = .terminal then decorate (WindowWorkMark.position w hw) (windowData w)
  else runningRow (windowData w)

omit [Inhabited Λ] in
theorem windowData_head_iff {n : ℕ} (w : WindowConfig Γ Λ) (hw : w.width = n)
    (i : Fin n) : (windowData w i).2 ≠ none ↔ i = WindowWorkMark.position w hw := by
  simp [windowData, restrict, windowRow, row, WindowWorkMark.position, Fin.ext_iff]

omit [Inhabited Λ] in
theorem windowData_at_head {n : ℕ} (w : WindowConfig Γ Λ) (hw : w.width = n) :
    windowData w (WindowWorkMark.position w hw) = (w.head, some w.state) := by
  exact WindowRowCodec.windowRow_head w

omit [Inhabited Λ] in
theorem windowData_other {n : ℕ} (w : WindowConfig Γ Λ) (hw : w.width = n)
    (i : Fin n) (hi : i ≠ WindowWorkMark.position w hw) : (windowData w i).2 = none := by
  by_contra hc
  exact hi ((windowData_head_iff w hw i).mp hc)

omit [Inhabited Λ] in
theorem windowDynamic_data {n : ℕ} (p : Phase) (w : WindowConfig Γ Λ)
    (hw : w.width = n) (i : Fin n) : (windowDynamic p w hw i).2 = windowData w i := by
  simp only [windowDynamic]
  split <;> rfl

theorem windowDynamic_admissible {n : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (w : WindowConfig Γ Λ) (hw : w.width = n)
    (ht : p = .terminal → WindowConfig.Terminal M w) : Admissible M (windowDynamic p w hw) := by
  have hn : 0 < n := (WindowWorkMark.position w hw).isLt.pos
  unfold windowDynamic
  split_ifs with hp
  · exact decorate_admissible M _ (WindowWorkMark.position w hw) w.state
      (congrArg Prod.snd (windowData_at_head w hw))
      (by rw [windowData_at_head w hw]; exact ht hp)
      (fun i hi => windowData_other w hw i hi)
  · exact running_admissible M hn _

/-- The color requirement at each concrete global phase. -/
def PhaseColors {n : ℕ} (p : Phase) (f : Fin n → Mazoyer.Color) : Prop :=
  ∀ i, match p with
    | .initial | .running => f i = .L
    | .verification => f i ≠ .F
    | .terminal => f i = .F

omit [Inhabited Λ] in
theorem window_consistent {n : ℕ} (p : Phase) (hp : p ≠ .initial)
    (s : Fin n → StaticInput.Symbol Γ) (w : WindowConfig Γ Λ) (hw : w.width = n)
    (l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color) (i : Fin (n + 2)) :
    CausalLocalSystem.Consistent (project
      (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i)) := by
  unfold state project
  simp only [LocalSystem.framedLabel]
  split_ifs
  · trivial
  · trivial
  · cases p with
    | initial => exact (hp rfl).elim
    | running => rfl
    | verification => rfl
    | terminal =>
        simp only [coarse, CausalLocalSystem.Consistent, windowDynamic, ite_true,
          decorate, ResetGrammar.resetTag]
        split_ifs <;> simp

theorem window_headHalted {n : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (s : Fin n → StaticInput.Symbol Γ) (w : WindowConfig Γ Λ) (hw : w.width = n)
    (l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color)
    (ht : WindowConfig.Terminal M w) (i : Fin (n + 2)) :
    HeadHalted M (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i) := by
  intro q hq
  unfold workCell state at hq ⊢
  simp only [LocalSystem.framedLabel] at hq ⊢
  split_ifs at hq ⊢
  · simp [LocalSystem.dynamicPart, blankCell] at hq
  · simp [LocalSystem.dynamicPart, blankCell] at hq
  · simp only [LocalSystem.dynamicPart, windowDynamic_data] at hq ⊢
    have hj := (windowData_head_iff w hw _).mp (by rw [hq]; simp)
    rw [hj, windowData_at_head w hw] at hq ⊢
    have hqq : w.state = q := Option.some.inj hq
    change M w.state w.head = none at ht
    simpa only [← hqq] using ht

theorem window_unary {n : ℕ} (M : TM0.Machine Γ Λ) (p : Phase) (hp : p ≠ .initial)
    (s : Fin n → StaticInput.Symbol Γ) (w : WindowConfig Γ Λ) (hw : w.width = n)
    (l r : Fin n) (f : Fin (n + 2) → Mazoyer.Color)
    (ht : p = .verification ∨ p = .terminal → WindowConfig.Terminal M w)
    (hf : PhaseColors p f) (i : Fin (n + 2)) :
    Unary M (state p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f i) := by
  constructor
  · unfold state
    simp only [LocalSystem.framedLabel, extendMark]
    split_ifs
    · simp
    · simp
    · cases p with
      | initial => exact (hp rfl).elim
      | running | verification | terminal =>
          simp only [windowDynamic_data, PositionTrack.mark_head_iff]
          exact (windowData_head_iff w hw _).symm
  · cases p with
    | initial => exact (hp rfl).elim
    | running => exact hf i
    | verification => exact ⟨hf i, window_headHalted M _ s w hw l r f (ht (Or.inl rfl)) i⟩
    | terminal => exact ⟨hf i, window_headHalted M _ s w hw l r f (ht (Or.inr rfl)) i⟩

/-- A genuine bounded machine window with arbitrary legal clock positions
and the stated concrete phase colors yields a fully legal product frame. -/
def windowFrame {m : ℕ} (M : TM0.Machine Γ Λ) (p : Phase) (hp : p ≠ .initial)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (l r : Fin (m + 1))
    (f : Fin (m + 3) → Mazoyer.Color)
    (ht : p = .verification ∨ p = .terminal → WindowConfig.Terminal M w)
    (hf : PhaseColors p f) : Frame M (m + 1) :=
  frameOfRows M p s (windowDynamic p w hw) (WindowWorkMark.position w hw) l r f hs
    (windowDynamic_admissible M p w hw (fun h => ht (Or.inr h)))
    (window_consistent p hp s w hw l r f)
    (window_unary M p hp s w hw l r f ht hf)
    (fun _ h => (hp h).elim)

@[simp] theorem windowFrame_phase {m : ℕ} (M : TM0.Machine Γ Λ) (p : Phase)
    (hp : p ≠ .initial) (s : Fin (m + 1) → StaticInput.Symbol Γ)
    (hs : StaticInput.Accepted (List.ofFn s)) (w : WindowConfig Γ Λ)
    (hw : w.width = m + 1) (l r : Fin (m + 1)) (f : Fin (m + 3) → Mazoyer.Color)
    (ht : p = .verification ∨ p = .terminal → WindowConfig.Terminal M w)
    (hf : PhaseColors p f) : (windowFrame M p hp s hs w hw l r f ht hf).phase = p := rfl

end TuranUniversality.Computation.ClockedFrameConstruction
