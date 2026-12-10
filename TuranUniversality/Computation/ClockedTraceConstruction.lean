module

public import TuranUniversality.Computation.ClockedInitialWord

/-!
# Genuine halting constructs a finite history of the actual product tables

The history uses the true bounded machine trajectory, the two outward clock
tracks, and the proved finite Mazoyer array.  No local-table correctness or
finite-history existence is assumed.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem FunctionalTrace

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem frame_ext {M : TM0.Machine Γ Λ} {n : ℕ} {F G : Frame M n}
    (h : F.label = G.label) : F = G := by
  cases F
  cases G
  cases h
  rfl

def synchronizationPhase (N t : ℕ) : Phase :=
  if t = 2 * N then .terminal else .verification

omit [Inhabited Γ] [Inhabited Λ] in
theorem synchronizationPhase_cases (N t : ℕ) :
    synchronizationPhase N t = .verification ∨ synchronizationPhase N t = .terminal := by
  unfold synchronizationPhase
  split_ifs <;> simp

omit [Inhabited Γ] [Inhabited Λ] in
theorem synchronizationColors (N : ℕ) (hN : 2 < N) (t : ℕ) (ht : t ≤ 2 * N) :
    PhaseColors (synchronizationPhase N t) (Mazoyer.finiteArray N t) := by
  have hsync := Mazoyer.synchronizes N hN
  intro i
  by_cases he : t = 2 * N
  · subst t
    simp only [synchronizationPhase, ite_true]
    exact hsync.1 i.val (by have := i.isLt; omega)
  · have hlt : t < 2 * N := by omega
    simp only [synchronizationPhase, he, ite_false]
    exact hsync.2 t hlt i.val (by have := i.isLt; omega)

def synchronizationFrame {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (hhalt : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (hm : 2 < m + 2) (t : ℕ) (ht : t ≤ 2 * (m + 2)) : Frame M (m + 1) :=
  haltedFrame M (synchronizationPhase (m + 2) t) (synchronizationPhase_cases (m + 2) t)
    s hs w hw hhalt l r (Mazoyer.finiteArray (m + 2) t) (synchronizationColors (m + 2) hm t ht)

theorem synchronizationFrame_zero {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (hhalt : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (hm : 2 < m + 2) :
    synchronizationFrame M s hs w hw hhalt l r hm 0 (Nat.zero_le _) =
      verificationFrame M s hs w hw hhalt l r (Mazoyer.arrayInitial (m + 2))
        (arrayInitial_nonfire (m + 2)) := by
  apply frame_ext
  funext i
  change state (synchronizationPhase (m + 2) 0) s
    (windowDynamic (synchronizationPhase (m + 2) 0) w hw)
    (WindowWorkMark.position w hw) l r (Mazoyer.finiteArray (m + 2) 0) i = _
  simp only [synchronizationPhase, show 0 ≠ 2 * (m + 2) by omega, ite_false,
    Mazoyer.finiteArray_initial]
  rfl

theorem synchronizationFrame_step {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (hhalt : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) (hm : 2 < m + 2) (t : ℕ) (ht : t < 2 * (m + 2)) :
    (synchronizationFrame M s hs w hw hhalt l r hm t (Nat.le_of_lt ht)).FullStep
      (synchronizationFrame M s hs w hw hhalt l r hm (t + 1) (by omega)) := by
  have hf : ∀ i, Mazoyer.finiteArray (m + 2) t i ≠ .F := fun i =>
    (Mazoyer.synchronizes (m + 2) hm).2 t ht i.val (by have := i.isLt; omega)
  have heq : synchronizationFrame M s hs w hw hhalt l r hm t (Nat.le_of_lt ht) =
      verificationFrame M s hs w hw hhalt l r (Mazoyer.finiteArray (m + 2) t) hf := by
    apply frame_ext
    funext i
    change state (synchronizationPhase (m + 2) t) s
      (windowDynamic (synchronizationPhase (m + 2) t) w hw)
      (WindowWorkMark.position w hw) l r (Mazoyer.finiteArray (m + 2) t) i = _
    simp only [synchronizationPhase, ne_of_lt ht, ite_false]
    rfl
  rw [heq]
  exact verification_fullStep M s hs w hw hhalt l r _ hf _
    (synchronizationPhase_cases (m + 2) (t + 1)) _
    (synchronizationColors (m + 2) hm (t + 1) (by omega)) (Mazoyer.finiteArray_step (m + 2) t)

/-- Every halted bounded window has an actual finite verification path to
the terminal phase, using the fixed six-color synchronizer. -/
theorem verification_reaches {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    (w : WindowConfig Γ Λ) (hw : w.width = m + 1) (hhalt : WindowConfig.Terminal M w)
    (l r : Fin (m + 1)) :
    ∃ F : Frame M (m + 1), F.phase = .terminal ∧
      Relation.ReflTransGen Frame.FullStep
        (verificationFrame M s hs w hw hhalt l r (Mazoyer.arrayInitial (m + 2))
          (arrayInitial_nonfire (m + 2))) F := by
  have hm : 2 < m + 2 := by
    have hn := (runningFrame M s hs w hw l r).width_ge_two
    omega
  have hpath : ∀ t (ht : t ≤ 2 * (m + 2)), Relation.ReflTransGen Frame.FullStep
      (synchronizationFrame M s hs w hw hhalt l r hm 0 (Nat.zero_le _))
      (synchronizationFrame M s hs w hw hhalt l r hm t ht) := by
    intro t
    induction t with
    | zero => intro _; exact .refl
    | succ t ih =>
        intro ht
        exact (ih (by omega)).tail (synchronizationFrame_step M s hs w hw hhalt l r hm t (by omega))
  refine ⟨synchronizationFrame M s hs w hw hhalt l r hm (2 * (m + 2)) (le_refl _), ?_, ?_⟩
  · change synchronizationPhase (m + 2) (2 * (m + 2)) = .terminal
    simp [synchronizationPhase]
  · rw [← synchronizationFrame_zero M s hs w hw hhalt l r hm]
    exact hpath _ _

/-- The finite machine trajectory is realized by the actual work cells and
two clocks, ending exactly at the two wall-adjacent clock positions. -/
theorem running_reaches {m : ℕ} (M : TM0.Machine Γ Λ)
    (s : Fin (m + 1) → StaticInput.Symbol Γ) (hs : StaticInput.Accepted (List.ofFn s))
    {T : ℕ} {w z : WindowConfig Γ Λ} (hrun : Run (WindowConfig.step M) T w z) :
    ∀ (hw : w.width = m + 1) (hz : z.width = m + 1) (l r : Fin (m + 1)),
      l.val = T → r.val + T = m →
      Relation.ReflTransGen Frame.FullStep (runningFrame M s hs w hw l r)
        (runningFrame M s hs z hz 0 (Fin.last m)) := by
  induction hrun with
  | zero w =>
      intro hw hz l r hl hr
      have hl' : l = 0 := Fin.ext hl
      have hr' : r = Fin.last m := Fin.ext (by simpa using hr)
      subst l
      subst r
      exact .refl
  | @succ T w b z hstep htail ih =>
      intro hw hz l r hl hr
      have hb : b.width = m + 1 := (WindowConfig.width_step M hstep).trans hw
      let l' : Fin (m + 1) := ⟨T, by have := l.isLt; omega⟩
      let r' : Fin (m + 1) := ⟨r.val + 1, by omega⟩
      have hpath := ih hb hz l' r' rfl (by dsimp [r']; omega)
      exact hpath.head (running_fullStep M s hs w b hw hb l r l' r'
        (by dsimp [l']; omega) rfl hstep)

omit [Inhabited Γ] [Inhabited Λ] in
theorem finite_trace_of_reaches {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ T : ℕ, ∃ rows : Fin (T + 1) → α, rows 0 = a ∧ rows (Fin.last T) = b ∧
      ∀ t : Fin T, r (rows t.castSucc) (rows t.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t => Fin.elim0 t⟩
  | @tail b c hab hbc ih =>
      obtain ⟨T, rows, h0, hT, hstep⟩ := ih
      let rows' : Fin (T + 2) → α := Fin.lastCases c rows
      refine ⟨T + 1, rows', ?_, ?_, ?_⟩
      · change Fin.lastCases c rows (0 : Fin (T + 1)).castSucc = a
        rw [Fin.lastCases_castSucc]
        exact h0
      · simp only [rows', Fin.lastCases_last]
      · intro t
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simp only [rows', Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [hT]
          exact hbc
        · simpa only [rows', ← Fin.castSucc_succ, Fin.lastCases_castSucc] using hstep j

/-- True halting of any nonempty ordinary input constructs a finite
initial-to-terminal history of all actual product rules.  Its initial
static row is the exact input, with the canonical clock-selected padding. -/
theorem exists_trace_of_halts (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom) :
    ∃ n H : ℕ, 0 < H ∧ ∃ rows : Fin (H + 1) → Frame M n,
      (rows 0).phase = .initial ∧ (rows (Fin.last H)).phase = .terminal ∧
      (∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ)) ∧
      StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static) := by
  cases input with
  | nil => exact (hinput rfl).elim
  | cons a v =>
      change (StateTransition.eval (TM0.step M) (TM0.init (a :: v))).Dom at hhalts
      obtain ⟨T, z, hrun, hterminal⟩ := (FunctionalTrace.eval_dom_iff _ _).mp hhalts
      obtain ⟨w, hc, ht⟩ := ClockedWindow.lift_run M hrun hterminal
        (ClockedWindow.initialWindow T T (a :: v))
        (ClockedWindow.initialWindow_toCfg T T (a :: v))
        (ClockedWindow.initialWindow_buffered T (a :: v))
      have hr := ClockedWindow.run_window M hc
      change Run (WindowConfig.step M) T (StaticInput.paddedWindow (T + 1) (T + 1) a v) w at hr
      have hw := (WindowConfig.width_reaches M hr.reaches).trans (staticWindow_width (T + 1) T a v)
      have hrunFrames := running_reaches M _ (staticRow_valid (T + 1) T a v).1 hr
        (staticWindow_width (T + 1) T a v) hw
        (leftInitialPosition T T v) (finishPosition (T + 1) T v) rfl (by
          simp only [finishPosition, staticWidth]
          omega)
      have hlaunch := (hrunFrames.head (canonicalInitial_fullStep M T T a v)).tail
        (launch_fullStep M _ (staticRow_valid (T + 1) T a v).1 w hw ht)
      obtain ⟨F, hF, hverification⟩ := verification_reaches M _
        (staticRow_valid (T + 1) T a v).1 w hw ht 0 (Fin.last _)
      obtain ⟨H, rows, h0, hH, hstep⟩ := finite_trace_of_reaches (hlaunch.trans hverification)
      have hp0 : (rows 0).phase = .initial := by rw [h0]; rfl
      have hpH : (rows (Fin.last H)).phase = .terminal := by rw [hH]; exact hF
      have hpositive : 0 < H := by
        by_contra hh
        have he : H = 0 := by omega
        subst H
        have hbad := hp0.symm.trans hpH
        cases hbad
      exact ⟨_, H, hpositive, rows, hp0, hpH, hstep,
        by rw [h0]; exact canonicalInitial_valid M T T a v⟩

end TuranUniversality.Computation.ClockedFrameConstruction
