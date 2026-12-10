module

public import TuranUniversality.Computation.ClockedPeriodic

/-!
# Full R1 for arbitrary actual periodic rows

This proof covers initialized and unreachable records alike.  An actual
clock head makes the running potential increase.  If there is no clock
head, the local grammar excludes every wall; entering verification then
creates only quiescent soldiers.  Arbitrary verification records themselves
are governed by the proved deterministic partial transition.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem phaseRank_injective : Function.Injective phaseRank := by
  intro a b h
  cases a <;> cases b <;> simp_all [phaseRank]

theorem reflTransGen_phase_rank {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (h : Relation.ReflTransGen (RowStep M) a b) :
    phaseRank (rowPhase a) ≤ phaseRank (rowPhase b) := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (rowStep_phase_rank M hs)

theorem reflTransGen_running_potential {n : ℕ} (M : TM0.Machine Γ Λ)
    {a b : CyclicRow n Γ Λ} (h : Relation.ReflTransGen (RowStep M) a b)
    (ha : rowPhase a = .running) (hb : rowPhase b = .running) :
    clockPotential a ≤ clockPotential b := by
  induction h with
  | refl => exact le_rfl
  | @tail b c hab hbc ih =>
    have hlo := reflTransGen_phase_rank M hab
    have hhi := rowStep_phase_rank M hbc
    have hmid : rowPhase b = .running := by
      apply phaseRank_injective
      rw [ha] at hlo
      rw [hb] at hhi
      omega
    exact (ih hmid).trans (rowStep_clock_potential M hmid hb hbc).1

theorem running_head_no_cycle {n : ℕ} (M : TM0.Machine Γ Λ) {a : CyclicRow n Γ Λ}
    (ha : rowPhase a = .running) (hhead : ∃ i, (a i).tracks.leftClock = .head)
    (hcycle : Relation.TransGen (RowStep M) a a) : False := by
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp hcycle
  have hlo := rowStep_phase_rank M hab
  have hhi := reflTransGen_phase_rank M hba
  have hb : rowPhase b = .running := by
    apply phaseRank_injective
    rw [ha] at hlo hhi
    omega
  have hstrict := (rowStep_clock_potential M ha hb hab).2 hhead
  have hweak := reflTransGen_running_potential M hba hb ha
  omega

def WallFree {n : ℕ} (row : CyclicRow n Γ Λ) : Prop :=
  ∀ i, ∃ st d, (row i).label = .cell st d

def Dormant {n : ℕ} (row : CyclicRow n Γ Λ) : Prop :=
  ∀ i, (row i).tracks.fire = .L

theorem rowStep_wallFree {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : WallFree a) (h : RowStep M a b) : WallFree b := by
  intro i
  obtain ⟨st, d, hi⟩ := ha i
  have he := (h.2.2 i).1.2
  change LocalSystem.Evolution M _ (a i).label _ (b i).label at he
  rw [hi] at he
  obtain ⟨d', hd', _⟩ := he
  exact ⟨st, d', hd'⟩

theorem rowStep_running_phase {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .running) (h : RowStep M a b) :
    rowPhase b = .running ∨ rowPhase b = .verification := by
  have he := (h.2.2 0).2
  change (a 0).phase = .running at ha
  simp only [AuxiliaryEvolution, ha] at he
  exact he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem wallFree_launch_dormant {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .running) (hb : rowPhase b = .verification)
    (hw : WallFree a) (h : RowStep M a b) : Dormant b := by
  intro i
  have hai := (row_phase_eq M h.1 i).trans ha
  have hbi := (row_phase_eq M h.2.1 i).trans hb
  have he := (h.2.2 i).2
  simp only [AuxiliaryEvolution, hai] at he
  rcases he with he | he
  · have hh := he.1
    rw [hbi] at hh
    cases hh
  · obtain ⟨st, d, hd⟩ := hw i
    simpa only [hd, launchColor] using he.2.2.2.2.2.2.2

theorem wallFree_dormant_step {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .verification) (hw : WallFree a) (hd : Dormant a)
    (h : RowStep M a b) : rowPhase b = .verification ∧ Dormant b := by
  have hfire (i : Fin (n + 1)) : fireNext (a ((finRotate (n + 1)).symm i))
      (a i) (a (finRotate (n + 1) i)) = .L := by
    obtain ⟨st, d, hi⟩ := hw i
    simp only [fireNext, hi, hd i, hd ((finRotate (n + 1)).symm i), hd (finRotate (n + 1) i)]
    rfl
  have he (i : Fin (n + 1)) := (h.2.2 i).2
  have hei (i : Fin (n + 1)) := (row_phase_eq M h.1 i).trans ha
  constructor
  · have hs := he 0
    simp only [AuxiliaryEvolution, hei 0, hfire 0] at hs
    exact hs.1
  · intro i
    have hs := he i
    simp only [AuxiliaryEvolution, hei i, hfire i] at hs
    exact hs.2.2.2.2.2

/-- A wall-free running row cannot reach the terminal stage, even if it
chooses verification without a work head.  Entry clears all colors to L. -/
theorem wallFree_running_no_terminal {n : ℕ} (M : TM0.Machine Γ Λ)
    {a z : CyclicRow n Γ Λ} (ha : rowPhase a = .running) (hw : WallFree a)
    (hpath : Relation.ReflTransGen (RowStep M) a z) : rowPhase z ≠ .terminal := by
  have hinv : WallFree z ∧ (rowPhase z = .running ∨ rowPhase z = .verification ∧ Dormant z) := by
    induction hpath with
    | refl => exact ⟨hw, Or.inl ha⟩
    | tail _ hs ih =>
      refine ⟨rowStep_wallFree M ih.1 hs, ?_⟩
      rcases ih.2 with hr | ⟨hv, hd⟩
      · rcases rowStep_running_phase M hr hs with hr' | hv'
        · exact Or.inl hr'
        · exact Or.inr ⟨hv', wallFree_launch_dormant M hr hv' ih.1 hs⟩
      · exact Or.inr (wallFree_dormant_step M hv ih.1 hd hs)
  rcases hinv.2 with h | ⟨h, _⟩ <;> simp [h]

def cycleIndex (n k : ℕ) : Fin (n + 1) := ⟨k % (n + 1), Nat.mod_lt _ (by omega)⟩

@[simp] theorem cycleIndex_periodic (n k : ℕ) :
    cycleIndex n (k + (n + 1)) = cycleIndex n k := by
  apply Fin.ext
  simp [cycleIndex]

@[simp] theorem cycleIndex_val {n : ℕ} (i : Fin (n + 1)) : cycleIndex n i.val = i := by
  apply Fin.ext
  simp [cycleIndex, Nat.mod_eq_of_lt i.isLt]

theorem cycleIndex_succ (n k : ℕ) :
    cycleIndex n (k + 1) = finRotate (n + 1) (cycleIndex n k) := by
  apply Fin.ext
  simp [cycleIndex, Fin.val_add, Nat.add_mod]

/-- An actual left wall in a finite cyclic row forces an actual clock head.
The interval is extracted from the old static wall grammar, then its real
position checks supply the head. -/
theorem leftWall_forces_clock_head {n : ℕ} (M : TM0.Machine Γ Λ) {row : CyclicRow n Γ Λ}
    (h : RowLegal M row) (j : Fin (n + 1)) (hj : (row j).label = .leftWall) :
    ∃ i, (row i).tracks.leftClock = .head := by
  let natRow : ℕ → State Γ Λ := fun i => row (cycleIndex n i)
  have hper (i : ℕ) : natRow (i + (n + 1)) = natRow i := by simp [natRow]
  have hhor (i : ℕ) : Horizontal M (natRow i) (natRow (i + 1)) := by
    simpa only [natRow, cycleIndex_succ] using h (cycleIndex n i)
  have hl : (project (natRow j.val)).2 = .leftWall := by simpa [natRow, project] using hj
  obtain ⟨w, _, hr, hc⟩ := CausalLocalSystem.wall_interval M (fun i => project (natRow i))
    (n + 1) (by omega) (fun i => congrArg project (hper i))
    (fun i => horizontal_project M (hhor i)) j.val hl
  let F : Frame M w :=
    { label := fun i => natRow (j.val + i.val)
      left_wall := by simpa [project] using hl
      right_wall := by simpa only [project, Fin.val_last, Nat.add_assoc] using hr
      interior := fun i => by
        obtain ⟨st, d, hd⟩ := hc i
        exact ⟨st, d, by simpa only [project, LocalSystem.centerIndex, Nat.add_assoc] using hd⟩
      horizontal := fun i => by
        simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using hhor (j.val + i.val) }
  exact ⟨cycleIndex n (j.val + F.leftPosition.val + 1), by
    simpa only [F, LocalSystem.centerIndex, natRow, Nat.add_assoc] using F.left_head⟩

/-- Absence of any clock head implies absence of walls.  This uses actual
horizontal finite grammar, not a global wall-free hypothesis. -/
theorem clock_head_or_wallFree {n : ℕ} (M : TM0.Machine Γ Λ) {row : CyclicRow n Γ Λ}
    (h : RowLegal M row) : (∃ i, (row i).tracks.leftClock = .head) ∨ WallFree row := by
  classical
  by_cases hh : ∃ i, (row i).tracks.leftClock = .head
  · exact Or.inl hh
  · right
    intro i
    cases hi : (row i).label with
    | cell st d => exact ⟨st, d, rfl⟩
    | leftWall => exact (hh (leftWall_forces_clock_head M h i hi)).elim
    | rightWall =>
      have hc := (h i).2.1.2.2.2
      change LocalSystem.Horizontal M (row i).label (row (finRotate (n + 1) i)).label at hc
      rw [hi] at hc
      have hl := CausalLocalSystem.rightWall_successor hc
      exact (hh (leftWall_forces_clock_head M h (finRotate (n + 1) i) hl)).elim

/-- Full R1 for the literal finite product table.  Every positive periodic
time cycle is forbidden from having a forward path to a terminal row,
including cycles in unreachable work or firing-squad configurations. -/
theorem no_cycle_to_terminal {n : ℕ} (M : TM0.Machine Γ Λ)
    {a z : CyclicRow n Γ Λ} (hcycle : Relation.TransGen (RowStep M) a a)
    (hpath : Relation.ReflTransGen (RowStep M) a z) (hz : rowPhase z = .terminal) : False := by
  obtain ⟨b, hab, _⟩ := Relation.TransGen.head'_iff.mp hcycle
  cases ha : rowPhase a with
  | initial =>
    cases hcycle with
    | single hs => exact rowStep_noninitial M hs ha
    | tail _ hs => exact rowStep_noninitial M hs ha
  | running =>
    rcases clock_head_or_wallFree M hab.1 with hh | hw
    · exact running_head_no_cycle M ha hh hcycle
    · exact wallFree_running_no_terminal M ha hw hpath hz
  | verification =>
    exact verification_no_cycle_to_terminal M (by simp [ha, phaseRank]) hcycle hpath hz
  | terminal => exact row_terminal_no_successor M ha hab

end TuranUniversality.Computation.ClockedLocalSystem
