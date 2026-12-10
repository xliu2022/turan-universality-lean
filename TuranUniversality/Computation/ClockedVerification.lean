module

public import TuranUniversality.Computation.ClockedR1
public import TuranUniversality.Computation.MazoyerArrays

/-!
# Actual product-frame verification is the proved Mazoyer trajectory

The color fields are read from every actual wall and interior position.
The real radius-one product transition gives exactly the executable finite
Mazoyer update, including its two fixed exterior values.  A verification
segment therefore has the exact first terminal time, rather than a supplied
height premise.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem rotate_predecessor {n : ℕ} (i : Fin (n + 1)) (hi : i.val ≠ 0) :
    (finRotate (n + 1)).symm i = ⟨i.val - 1, by omega⟩ := by
  have hh := finRotate_of_lt (show i.val - 1 < n by omega)
  have hr : finRotate (n + 1) (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = i :=
    hh.trans (Fin.ext (by change i.val - 1 + 1 = i.val; omega))
  apply (finRotate (n + 1)).injective
  simpa only [Equiv.apply_symm_apply] using hr.symm

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

include F in
theorem width_ge_two : 2 ≤ n := by
  obtain ⟨k, a, w, c, hs⟩ := (StaticInput.accepted_iff _).mp F.projectFrame.toFrame.static_accepted
  have hlen := congrArg List.length hs
  simp only [List.length_ofFn, List.length_append, List.length_replicate,
    List.length_cons, List.length_map] at hlen
  omega

theorem label_left_iff (i : Fin (n + 2)) : (F.label i).label = .leftWall ↔ i.val = 0 := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi, F.left_wall]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi, F.right_wall]
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hij : i = LocalSystem.centerIndex j := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, j]
        omega
      rw [hij, F.cell_at]
      simp [LocalSystem.centerIndex]

theorem label_right_iff (i : Fin (n + 2)) : (F.label i).label = .rightWall ↔ i.val = n + 1 := by
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    simp [hi, F.left_wall]
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      simp [hi, F.right_wall]
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hij : i = LocalSystem.centerIndex j := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, j]
        omega
      rw [hij, F.cell_at]
      have hj := j.isLt
      constructor
      · intro hc
        cases hc
      · intro hc
        change j.val + 1 = n + 1 at hc
        omega

theorem rowLegal : RowLegal M F.label := by
  intro i
  by_cases hi : i.val = n + 1
  · have heq : i = Fin.last (n + 1) := Fin.ext hi
    subst i
    rw [finRotate_last]
    have hp : (F.label (Fin.last (n + 1))).phase = (F.label 0).phase := F.phase_eq _
    refine ⟨hp, ?_, F.unary _, F.unary _, ?_, ?_, ?_, ?_⟩
    · refine ⟨congrArg coarse hp, ?_, ?_, ?_⟩
      · simp only [project, CausalLocalSystem.Consistent, F.right_wall]
      · simp only [project, CausalLocalSystem.Consistent, F.left_wall]
      · simp only [project, F.right_wall, F.left_wall, LocalSystem.Horizontal,
          LocalSystem.Unary, LocalSystem.HorizontalCore, and_self]
    · simp only [TrackPair, F.right_wall, F.left_wall]
    · simp only [TrackPair, F.right_wall, F.left_wall]
    · simp only [TrackPair, F.right_wall, F.left_wall]
    · simp only [InitialClockPair, F.right_wall, implies_true]
  · have hlt : i.val < n + 1 := by omega
    have hrot := finRotate_of_lt hlt
    have heq : (⟨i.val, by omega⟩ : Fin (n + 2)) = i := rfl
    rw [heq] at hrot
    rw [hrot]
    exact F.horizontal ⟨i.val, hlt⟩

def FullStep (G : Frame M n) : Prop :=
  ∀ i : Fin (n + 2), Evolution M (F.label ((finRotate (n + 2)).symm i))
    (F.label i) (F.label (finRotate (n + 2) i)) (G.label i)

theorem fullStep_rowStep {G : Frame M n} (h : F.FullStep G) : RowStep M F.label G.label :=
  ⟨F.rowLegal, G.rowLegal, h⟩

def colors : Fin (n + 2) → Mazoyer.Color := fun i => (F.label i).tracks.fire

theorem fireNext_eq (i : Fin (n + 2)) :
    fireNext (F.label ((finRotate (n + 2)).symm i)) (F.label i)
      (F.label (finRotate (n + 2) i)) = Mazoyer.arrayUpdate F.colors i := by
  have hl := F.label_left_iff i
  have hr := F.label_right_iff i
  unfold fireNext Mazoyer.arrayUpdate
  congr 1
  · by_cases hi : i.val = 0
    · rw [dite_eq_left hi, hl.mpr hi]
    · rw [dite_eq_right hi, rotate_predecessor i hi]
      cases he : (F.label i).label with
      | leftWall => exact (hi (hl.mp he)).elim
      | rightWall => rfl
      | cell st d => rfl
  · by_cases hi : i.val + 1 < n + 2
    · rw [dite_eq_left hi]
      have hn : i.val ≠ n + 1 := by omega
      have hrot : finRotate (n + 2) i = (⟨i.val + 1, hi⟩ : Fin (n + 2)) := by
        exact finRotate_of_lt (show i.val < n + 1 by omega)
      rw [hrot]
      cases he : (F.label i).label with
      | leftWall => rfl
      | rightWall => exact (hn (hr.mp he)).elim
      | cell st d => rfl
    · have hn : i.val = n + 1 := by omega
      rw [dite_eq_right hi, hr.mpr hn]

theorem colors_step {G : Frame M n} (hp : F.phase = .verification) (h : F.FullStep G) :
    G.colors = Mazoyer.arrayUpdate F.colors := by
  funext i
  have he := (h i).2
  have hip := (F.phase_eq i).trans hp
  simp only [AuxiliaryEvolution, hip] at he
  exact he.2.2.2.2.2.trans (F.fireNext_eq i)

theorem colors_nonfire (hp : F.phase = .verification) (i : Fin (n + 2)) : F.colors i ≠ .F := by
  have hu := (F.unary i).2
  have hip := (F.phase_eq i).trans hp
  rw [hip] at hu
  exact hu.1

theorem colors_terminal (hp : F.phase = .terminal) (i : Fin (n + 2)) : F.colors i = .F := by
  have hu := (F.unary i).2
  have hip := (F.phase_eq i).trans hp
  rw [hip] at hu
  exact hu.1

theorem launch_colors {G : Frame M n} (hp : F.phase = .running) (hq : G.phase = .verification)
    (h : F.FullStep G) : G.colors = Mazoyer.arrayInitial (n + 1) := by
  funext i
  have he := (h i).2
  have hip := (F.phase_eq i).trans hp
  have hiq := (G.phase_eq i).trans hq
  simp only [AuxiliaryEvolution, hip] at he
  rcases he with he | he
  · have hh := he.1
    rw [hiq] at hh
    cases hh
  · change (G.label i).tracks.fire = _
    rw [he.2.2.2.2.2.2.2]
    unfold launchColor Mazoyer.arrayInitial
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, (F.label_left_iff i).mpr hi]
    · rw [ite_eq_right hi]
      cases he : (F.label i).label with
      | leftWall => exact (hi ((F.label_left_iff i).mp he)).elim
      | rightWall => rfl
      | cell st d => rfl

end Frame

/-- In an actual verification segment every nonfinal row is still in
verification: terminal records have no successor. -/
theorem verification_trace_before (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n) (h0 : (rows 0).phase = .verification)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ)) :
    ∀ t : Fin T, (rows t.castSucc).phase = .verification := by
  have hrank (t : Fin (T + 1)) : 2 ≤ phaseRank (rows t).phase := by
    refine Fin.induction (by simp [h0, phaseRank]) (fun j ih => ?_) t
    exact ih.trans (rowStep_phase_rank M ((rows j.castSucc).fullStep_rowStep (hstep j)))
  intro t
  have ht := hrank t.castSucc
  cases hp : (rows t.castSucc).phase with
  | initial => simp [hp, phaseRank] at ht
  | running => simp [hp, phaseRank] at ht
  | verification => rfl
  | terminal =>
    exact (row_terminal_no_successor M hp
      ((rows t.castSucc).fullStep_rowStep (hstep t))).elim

/-- Exact duration of a real product verification segment launched by a
real running-to-verification transition. -/
theorem verification_duration (M : TM0.Machine Γ Λ) {n T : ℕ}
    (source : Frame M n) (rows : Fin (T + 1) → Frame M n)
    (hsource : source.phase = .running) (h0 : (rows 0).phase = .verification)
    (hlaunch : source.FullStep (rows 0))
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))
    (hlast : (rows (Fin.last T)).phase = .terminal) : T = 2 * (n + 1) := by
  have hn := source.width_ge_two
  have hbefore := verification_trace_before M rows h0 hstep
  exact Mazoyer.array_trace_duration (n + 1) T (by omega) (fun t => (rows t).colors)
    (source.launch_colors hsource h0 hlaunch)
    (fun t => (rows t.castSucc).colors_step (hbefore t) (hstep t))
    (fun t => (rows t.castSucc).colors_nonfire (hbefore t) 0)
    ((rows (Fin.last T)).colors_terminal hlast 0)

/-- The actual verification alone is at least as high as the full horizontal
wall interval, the quantitative hypothesis needed by the physical kernel. -/
theorem width_le_verification_duration (M : TM0.Machine Γ Λ) {n T : ℕ}
    (source : Frame M n) (rows : Fin (T + 1) → Frame M n)
    (hsource : source.phase = .running) (h0 : (rows 0).phase = .verification)
    (hlaunch : source.FullStep (rows 0))
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))
    (hlast : (rows (Fin.last T)).phase = .terminal) : n + 2 ≤ T := by
  rw [verification_duration M source rows hsource h0 hlaunch hstep hlast]
  omega

end TuranUniversality.Computation.ClockedLocalSystem
