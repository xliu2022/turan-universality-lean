module

public import TuranUniversality.Computation.ClockedCanonicalUnique

/-!
# Reading every wall interval of an actual finite cyclic history

A history here consists only of actual finite-periodic rows and their
literal horizontal, radius-one, prefix, and boundary-flag checks.  It does
not assume a wall interval, a machine run, or canonical dimensions.  Each
wall interval is read from those checks and is a full genuine clocked
history, including both wall transitions.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- The left wall ignores the cell outside its own interval. -/
theorem evolution_leftWall_change_left (M : TM0.Machine Γ Λ) {l l' a r b : State Γ Λ}
    (ha : a.label = .leftWall) (hu : Unary M a) (h : Evolution M l a r b) : Evolution M l' a r b := by
  have hm := hu.1
  rw [ha] at hm
  cases hp : a.phase <;>
    simpa only [Evolution, CausalLocalSystem.Evolution, project, LocalSystem.Evolution,
      AuxiliaryEvolution, hp, ha, ClockEnds, hm.2.1, hm.2.2, fireNext, reduceCtorEq, false_implies, true_and, and_true] using h

/-- The right wall ignores the cell outside its own interval. -/
theorem evolution_rightWall_change_right (M : TM0.Machine Γ Λ) {l a r r' b : State Γ Λ}
    (ha : a.label = .rightWall) (hu : Unary M a) (h : Evolution M l a r b) : Evolution M l a r' b := by
  have hm := hu.1
  rw [ha] at hm
  cases hp : a.phase <;>
    simpa only [Evolution, CausalLocalSystem.Evolution, project, LocalSystem.Evolution,
      AuxiliaryEvolution, hp, ha, ClockEnds, hm.2.1, hm.2.2, fireNext, reduceCtorEq, false_implies, true_and, and_true] using h

structure CyclicHistory (M : TM0.Machine Γ Λ) (input : List Γ) (W H : ℕ) where
  width_pos : 0 < W
  row : Fin (H + 1) → ℕ → State Γ Λ
  periodic : ∀ t i, row t (i + W) = row t i
  horizontal : ∀ t i, Horizontal M (row t i) (row t (i + 1))
  evolution : ∀ t : Fin H, ∀ i, Evolution M (row t.castSucc i) (row t.castSucc (i + 1))
    (row t.castSucc (i + 2)) (row t.succ (i + 1))
  initial : ∀ i, (row 0 i).phase = .initial
  terminal : ∀ i, (row (Fin.last H) i).phase = .terminal
  prefix_check : ∀ i, LocalSystem.IsStart (row 0 i).label → ∀ j,
    j < (CausalLocalSystem.inputSymbols input).length →
      LocalSystem.staticPart (row 0 (i + j)).label = (CausalLocalSystem.inputSymbols input)[j]?

namespace CyclicHistory
variable {M : TM0.Machine Γ Λ} {input : List Γ} {W H : ℕ}
  (A : CyclicHistory M input W H)

include A in
theorem height_pos : 0 < H := by
  by_contra hnot
  have hi : Fin.last H = (0 : Fin (H + 1)) := Fin.ext (show H = 0 by omega)
  have h := A.terminal 0
  rw [hi, A.initial] at h
  cases h

theorem centered_evolution (t : Fin H) (i : ℕ) :
    Evolution M (A.row t.castSucc (i + W - 1)) (A.row t.castSucc i)
      (A.row t.castSucc (i + 1)) (A.row t.succ i) := by
  have h := A.evolution t (i + W - 1)
  have hw := A.width_pos
  rw [show i + W - 1 + 1 = i + W by omega,
    show i + W - 1 + 2 = (i + 1) + W by omega, A.periodic, A.periodic, A.periodic] at h
  exact h

theorem left_wall_time (i : ℕ) (hi : (A.row 0 i).label = .leftWall) (t : Fin (H + 1)) :
    (A.row t i).label = .leftWall := by
  refine Fin.induction hi (fun j ih => ?_) t
  have he := (A.centered_evolution j i).1.2
  change LocalSystem.Evolution M _ (A.row j.castSucc i).label _ (A.row j.succ i).label at he
  simpa only [ih, LocalSystem.Evolution] using he

theorem right_wall_time (i : ℕ) (hi : (A.row 0 i).label = .rightWall) (t : Fin (H + 1)) :
    (A.row t i).label = .rightWall := by
  refine Fin.induction hi (fun j ih => ?_) t
  have he := (A.centered_evolution j i).1.2
  change LocalSystem.Evolution M _ (A.row j.castSucc i).label _ (A.row j.succ i).label at he
  simpa only [ih, LocalSystem.Evolution] using he

theorem cell_time (i : ℕ) (st : StaticInput.Symbol Γ) (d : ResetProtocol.Symbol Γ Λ)
    (hi : (A.row 0 i).label = .cell st d) (t : Fin (H + 1)) :
    ∃ d', (A.row t i).label = .cell st d' := by
  refine Fin.induction ⟨d, hi⟩ (fun j ih => ?_) t
  obtain ⟨d', hd⟩ := ih
  have he := (A.centered_evolution j i).1.2
  change LocalSystem.Evolution M _ (A.row j.castSucc i).label _ (A.row j.succ i).label at he
  rw [hd] at he
  obtain ⟨d'', hd'', _⟩ := he
  exact ⟨d'', hd''⟩

/-- Only actual wall locations and interior labels describe an interval. -/
structure Interval (offset n : ℕ) : Prop where
  left : (A.row 0 offset).label = .leftWall
  right : (A.row 0 (offset + n + 1)).label = .rightWall
  inside : ∀ i : Fin n, ∃ st d, (A.row 0 (offset + i.val + 1)).label = .cell st d

variable {offset n : ℕ} (I : A.Interval offset n)

def wallFrame (t : Fin (H + 1)) : Frame M n where
  label := fun i => A.row t (offset + i.val)
  left_wall := by simpa using A.left_wall_time offset I.left t
  right_wall := by simpa only [Fin.val_last, Nat.add_assoc] using A.right_wall_time _ I.right t
  interior := by
    intro i
    obtain ⟨st, d, hd⟩ := I.inside i
    obtain ⟨d', hd'⟩ := A.cell_time _ st d hd t
    exact ⟨st, d', by simpa only [LocalSystem.centerIndex, Nat.add_assoc] using hd'⟩
  horizontal := fun i => by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using A.horizontal t (offset + i.val)

theorem wallFrame_initial : (A.wallFrame I 0).phase = .initial := by
  simpa only [Frame.phase, wallFrame, Fin.val_zero, Nat.add_zero] using A.initial offset

theorem wallFrame_terminal : (A.wallFrame I (Fin.last H)).phase = .terminal := by
  simpa only [Frame.phase, wallFrame, Fin.val_zero, Nat.add_zero] using A.terminal offset

/-- Both actual walls satisfy their transition checks after cutting the
interval from a possibly larger multiwall horizontal cycle. -/
theorem wallFrame_fullStep (t : Fin H) : (A.wallFrame I t.castSucc).FullStep (A.wallFrame I t.succ) := by
  intro i
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    have hpred : (finRotate (n + 2)).symm 0 = Fin.last (n + 1) := by
      apply (finRotate (n + 2)).injective
      simp
    have hnext : finRotate (n + 2) 0 = (⟨1, by omega⟩ : Fin (n + 2)) :=
      finRotate_of_lt (show 0 < n + 1 by omega)
    rw [hpred, hnext]
    have he := A.centered_evolution t offset
    have hc := (A.horizontal t.castSucc offset).2.2.1
    have hl := A.left_wall_time offset I.left t.castSucc
    have he' := evolution_leftWall_change_left M (l' := A.row t.castSucc (offset + n + 1)) hl hc he
    simpa only [wallFrame, Fin.val_last, Fin.val_zero, Nat.add_zero, Nat.add_assoc] using he'
  · by_cases hn : i.val = n + 1
    · have hi : i = Fin.last (n + 1) := Fin.ext hn
      subst i
      have hpred := rotate_predecessor (Fin.last (n + 1)) (by simp)
      rw [hpred, finRotate_last]
      have he := A.evolution t (offset + n)
      have hc := (A.horizontal t.castSucc (offset + n + 1)).2.2.1
      have hr := A.right_wall_time _ I.right t.castSucc
      have he' := evolution_rightWall_change_right M (r' := A.row t.castSucc offset) hr hc he
      simpa only [wallFrame, Fin.val_last, Fin.val_zero, Nat.add_zero, Nat.add_assoc,
        Nat.add_sub_cancel] using he'
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      have hi : i = LocalSystem.centerIndex j :=
        Fin.ext (by change i.val = i.val - 1 + 1; omega)
      rw [hi, LocalSystem.rotate_center, LocalSystem.rotate_symm_center]
      simpa only [wallFrame, LocalSystem.leftIndex, LocalSystem.centerIndex,
        LocalSystem.rightIndex, Nat.add_assoc] using A.evolution t (offset + j.val)

theorem wallFrame_valid : StaticInput.Valid input (List.ofFn (A.wallFrame I 0).projectFrame.toFrame.static) := by
  apply (A.wallFrame I 0).projectFrame.input_valid_of_forward input
    (fun i => project (A.row 0 (offset + i))) (fun _ => rfl)
  intro i hi j hj
  simpa only [project, Nat.add_assoc] using A.prefix_check (offset + i) hi j hj

/-- Any two actual wall intervals, even in different cyclic histories,
have the identical primitive accepting history. -/
theorem intervals_unique {W' H' : ℕ} (B : CyclicHistory M input W' H') {offset' n' : ℕ}
    (J : B.Interval offset' n') :
    n = n' ∧ H = H' ∧ HEq (A.wallFrame I) (B.wallFrame J) :=
  canonical_trace_unique M input (A.wallFrame I) (B.wallFrame J)
    (A.wallFrame_initial I) (A.wallFrame_terminal I) (A.wallFrame_fullStep I) (A.wallFrame_valid I)
    (B.wallFrame_initial J) (B.wallFrame_terminal J) (B.wallFrame_fullStep J) (B.wallFrame_valid J)

/-- A real left wall forces its own nonempty wall interval. -/
theorem interval_of_left (o : ℕ) (ho : (A.row 0 o).label = .leftWall) :
    ∃ w, A.Interval o w := by
  obtain ⟨w, _, hr, hc⟩ := CausalLocalSystem.wall_interval M (fun i => project (A.row 0 i))
    W A.width_pos (fun i => congrArg project (A.periodic 0 i))
    (fun i => horizontal_project M (A.horizontal 0 i)) o ho
  exact ⟨w, ho, hr, hc⟩

/-- The actual eligible seed creates an actual wall interval; no frame
premise has to be supplied by the graph readback. -/
theorem interval_of_seed (hseed : seed (A.row 0 0) = true) :
    ∃ o w, A.Interval o w := by
  obtain ⟨o, w, _, hl, hr, hc⟩ := CausalLocalSystem.wall_interval_of_seed M
    (fun i => project (A.row 0 i)) W A.width_pos
    (fun i => congrArg project (A.periodic 0 i))
    (fun i => horizontal_project M (A.horizontal 0 i)) hseed
  exact ⟨o, w, hl, hr, hc⟩

end CyclicHistory

end TuranUniversality.Computation.ClockedLocalSystem
