module

public import TuranUniversality.Computation.ClockedFrames
public import TuranUniversality.Computation.CausalWallExtraction

/-!
# Arbitrary periodic rows of the concrete clocked local system

A row is the actual finite cyclic tuple of product states.  Its edge relation
checks the concrete radius-one table at every position.  The lemmas here
apply also to auxiliary records that were not initialized from an input.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing PositionTrack FunctionalTrace

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def phaseRank : Phase → ℕ
  | .initial => 0 | .running => 1 | .verification => 2 | .terminal => 3

theorem evolution_phase_rank (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (h : Evolution M l a r b) : phaseRank a.phase ≤ phaseRank b.phase := by
  have ha := h.2
  cases hp : a.phase with
  | initial => simp [phaseRank]
  | running =>
    simp only [AuxiliaryEvolution, hp] at ha
    rcases ha with h | h
    · simp [h.1, phaseRank]
    · simp [h.1, phaseRank]
  | verification =>
    simp only [AuxiliaryEvolution, hp] at ha
    rw [ha.1]
    split_ifs <;> simp [phaseRank]
  | terminal => simp [AuxiliaryEvolution, hp] at ha

theorem evolution_target_noninitial (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (h : Evolution M l a r b) : b.phase ≠ .initial := by
  have ha := h.2
  cases hp : a.phase with
  | initial =>
    simp only [AuxiliaryEvolution, hp] at ha
    simp [ha.1]
  | running =>
    simp only [AuxiliaryEvolution, hp] at ha
    rcases ha with h | h <;> simp [h.1]
  | verification =>
    simp only [AuxiliaryEvolution, hp] at ha
    rw [ha.1]
    split_ifs <;> simp
  | terminal => simp [AuxiliaryEvolution, hp] at ha

abbrev CyclicRow (n : ℕ) (Γ Λ : Type*) := Fin (n + 1) → State Γ Λ

def RowLegal {n : ℕ} (M : TM0.Machine Γ Λ) (row : CyclicRow n Γ Λ) : Prop :=
  ∀ i, Horizontal M (row i) (row (finRotate (n + 1) i))

def rowPhase {n : ℕ} (row : CyclicRow n Γ Λ) : Phase := (row 0).phase

def RowStep {n : ℕ} (M : TM0.Machine Γ Λ) (a b : CyclicRow n Γ Λ) : Prop :=
  RowLegal M a ∧ RowLegal M b ∧ ∀ i,
    Evolution M (a ((finRotate (n + 1)).symm i)) (a i)
      (a (finRotate (n + 1) i)) (b i)

theorem row_phase_eq {n : ℕ} (M : TM0.Machine Γ Λ) {row : CyclicRow n Γ Λ}
    (h : RowLegal M row) (i : Fin (n + 1)) : (row i).phase = rowPhase row := by
  refine Fin.induction rfl (fun j ih => ?_) i
  have hj := (h j.castSucc).1
  have hrot : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
  rw [hrot] at hj
  exact hj.symm.trans ih

theorem rowStep_phase_rank {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (h : RowStep M a b) : phaseRank (rowPhase a) ≤ phaseRank (rowPhase b) :=
  evolution_phase_rank M (h.2.2 0)

theorem rowStep_noninitial {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (h : RowStep M a b) : rowPhase b ≠ .initial := evolution_target_noninitial M (h.2.2 0)

theorem row_terminal_no_successor {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .terminal) : ¬RowStep M a b := by
  intro h
  exact terminal_no_successor M ha (h.2.2 0)

/-- The literal deterministic target of the verification rule. -/
def verificationNext (l a r : State Γ Λ) : State Γ Λ :=
  let f := fireNext l a r
  let p := if f = .F then Phase.terminal else Phase.verification
  ⟨p, freezeLabel p a.tracks.work a.label,
    ⟨a.tracks.work, a.tracks.leftClock, a.tracks.rightClock, f⟩⟩

theorem evolution_verification_eq (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (ha : a.phase = .verification) (h : Evolution M l a r b) :
    b = verificationNext l a r := by
  have he := h.2
  simp only [AuxiliaryEvolution, ha] at he
  apply State.ext he.1
  · exact he.2.1.trans (congrArg (fun p => freezeLabel p a.tracks.work a.label) he.1)
  · exact Tracks.ext he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2

def verificationUpdate {n : ℕ} (row : CyclicRow n Γ Λ) : CyclicRow n Γ Λ :=
  fun i => verificationNext (row ((finRotate (n + 1)).symm i)) (row i)
    (row (finRotate (n + 1) i))

def verificationStep {n : ℕ} (row : CyclicRow n Γ Λ) : Option (CyclicRow n Γ Λ) :=
  if rowPhase row = .verification then some (verificationUpdate row) else none

theorem rowStep_verification {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .verification) (h : RowStep M a b) : verificationStep a = some b := by
  have hb : b = verificationUpdate a := by
    funext i
    apply evolution_verification_eq M ((row_phase_eq M h.1 i).trans ha) (h.2.2 i)
  simp [verificationStep, ha, hb]

theorem rowStep_above_verification {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : 2 ≤ phaseRank (rowPhase a)) (h : RowStep M a b) :
    verificationStep a = some b ∧ 2 ≤ phaseRank (rowPhase b) := by
  have hab := rowStep_phase_rank M h
  refine ⟨?_, ha.trans hab⟩
  cases hp : rowPhase a with
  | initial => simp [hp, phaseRank] at ha
  | running => simp [hp, phaseRank] at ha
  | verification => exact rowStep_verification M hp h
  | terminal => exact (row_terminal_no_successor M hp h).elim

theorem reflTransGen_verification_run {n : ℕ} (M : TM0.Machine Γ Λ)
    {a b : CyclicRow n Γ Λ} (h : Relation.ReflTransGen (RowStep M) a b)
    (ha : 2 ≤ phaseRank (rowPhase a)) :
    ∃ k, Run verificationStep k a b ∧ 2 ≤ phaseRank (rowPhase b) := by
  induction h with
  | refl => exact ⟨0, .zero _, ha⟩
  | tail _ hs ih =>
    obtain ⟨k, hk, hb⟩ := ih
    obtain ⟨hstep, hc⟩ := rowStep_above_verification M hb hs
    exact ⟨k + 1, hk.tail hstep, hc⟩

theorem transGen_verification_run {n : ℕ} (M : TM0.Machine Γ Λ)
    {a b : CyclicRow n Γ Λ} (h : Relation.TransGen (RowStep M) a b)
    (ha : 2 ≤ phaseRank (rowPhase a)) :
    ∃ k, 0 < k ∧ Run verificationStep k a b ∧ 2 ≤ phaseRank (rowPhase b) := by
  induction h with
  | single hs =>
    obtain ⟨hstep, hb⟩ := rowStep_above_verification M ha hs
    exact ⟨1, by omega, .succ hstep (.zero _), hb⟩
  | tail _ hs ih =>
    obtain ⟨k, hk, hrun, hb⟩ := ih
    obtain ⟨hstep, hc⟩ := rowStep_above_verification M hb hs
    exact ⟨k + 1, by omega, hrun.tail hstep, hc⟩

/-- R1 for every actual periodic verification row, including arbitrary
unreachable firing-squad records. -/
theorem verification_no_cycle_to_terminal {n : ℕ} (M : TM0.Machine Γ Λ)
    {a z : CyclicRow n Γ Λ} (ha : 2 ≤ phaseRank (rowPhase a))
    (hcycle : Relation.TransGen (RowStep M) a a)
    (hpath : Relation.ReflTransGen (RowStep M) a z) (hz : rowPhase z = .terminal) : False := by
  obtain ⟨k, hk, hc, _⟩ := transGen_verification_run M hcycle ha
  obtain ⟨m, hm, _⟩ := reflTransGen_verification_run M hpath ha
  exact FunctionalTrace.no_cycle_to_terminal hk hc hm (by simp [verificationStep, hz])

/-- Local clock potential is nondecreasing at every cell, and strictly
increases at an actual left-moving clock head. -/
theorem running_clock_rank (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (hh : Horizontal M a r) (ha : a.phase = .running) (hb : b.phase = .running)
    (he : Evolution M l a r b) :
    rank a.tracks.leftClock ≤ rank b.tracks.leftClock ∧
      (a.tracks.leftClock = .head → rank a.tracks.leftClock < rank b.tracks.leftClock) := by
  have hau := hh.2.2.1
  have hru := hh.2.2.2.1
  have hp := hh.2.2.2.2.2.1
  have he' := he.2
  simp only [AuxiliaryEvolution, ha] at he'
  rcases he' with he' | he'
  swap
  · have hc := he'.1
    rw [hb] at hc
    cases hc
  have hbclock := he'.2.2.2.1
  cases hal : a.label with
  | leftWall =>
    have hmark : a.tracks.leftClock = .pre := by
      have h := hau.1
      simp only [hal] at h
      exact h.2.1
    simp only [hal] at hbclock
    simp [hbclock, hmark]
  | rightWall =>
    have hmark : a.tracks.leftClock = .post := by
      have h := hau.1
      simp only [hal] at h
      exact h.2.1
    simp only [hal] at hbclock
    simp [hbclock, hmark]
  | cell st d =>
    simp only [hal] at hbclock
    rw [hbclock]
    cases hrl : r.label with
    | leftWall => simp [TrackPair, hal, hrl] at hp
    | rightWall =>
      have hrmark : r.tracks.leftClock = .post := by
        have h := hru.1
        simp only [hrl] at h
        exact h.2.1
      rw [hrmark]
      have hend : Ends a.tracks.leftClock := by simpa [TrackPair, hal, hrl] using hp
      cases hm : a.tracks.leftClock <;> simp_all [Ends, leftLocal, rank]
    | cell st' d' =>
      have hadj : Adjacent a.tracks.leftClock r.tracks.leftClock := by
        simpa [TrackPair, hal, hrl] using hp
      exact ⟨leftLocal_rank hadj, fun hm => by
        rw [hm]
        exact leftLocal_head_rank (hm ▸ hadj)⟩

def clockPotential {n : ℕ} (row : CyclicRow n Γ Λ) : ℕ :=
  ∑ i, rank (row i).tracks.leftClock

theorem rowStep_clock_potential {n : ℕ} (M : TM0.Machine Γ Λ) {a b : CyclicRow n Γ Λ}
    (ha : rowPhase a = .running) (hb : rowPhase b = .running) (h : RowStep M a b) :
    clockPotential a ≤ clockPotential b ∧
      ((∃ i, (a i).tracks.leftClock = .head) → clockPotential a < clockPotential b) := by
  have hl (i : Fin (n + 1)) := running_clock_rank M (h.1 i)
    ((row_phase_eq M h.1 i).trans ha) ((row_phase_eq M h.2.1 i).trans hb) (h.2.2 i)
  constructor
  · exact Finset.sum_le_sum fun i _ => (hl i).1
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => (hl j).1) ⟨i, Finset.mem_univ _, (hl i).2 hi⟩

end TuranUniversality.Computation.ClockedLocalSystem
