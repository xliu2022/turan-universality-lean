module

public import TuranUniversality.Computation.CausalLocalSystem
public import TuranUniversality.Computation.PositionTrack
public import TuranUniversality.Computation.MazoyerSynchronization

/-!
# Actual finite two-clock and firing-squad product tables

This is a literal finite alphabet and radius-one predicate, not a supplied
correctness certificate.  Three position tracks, the actual TM0 cell, and
Mazoyer's six-color automaton are the only dynamic records.  A running head
with an undefined instruction forces verification; the two clock heads must
then be next to their respective walls.  The common horizontal stage lets
the left wall initialize the general at verification entry.  A wall-free row
therefore initializes only quiescent soldiers.

During verification all work and clock records freeze.  The next color
uniquely determines whether the next stage is verification or terminal.
Consequently an all-fired verification row cannot retain a self-loop and
then choose to exit.  Terminal states have no outgoing transition.

Projection to the earlier causal machine alphabet is proved for every local
tuple and finite wall frame.  The additional, generally noninjective state
fields are projected on the actual labels, without any injective-kind claim.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing Cellular
open PositionTrack (Mark)

inductive Phase where
  | initial | running | verification | terminal
  deriving DecidableEq, Repr

instance phaseFintype : Fintype Phase where
  elems := {.initial, .running, .verification, .terminal}
  complete p := by cases p <;> simp

@[ext] structure Tracks where
  work : Mark
  leftClock : Mark
  rightClock : Mark
  fire : Mazoyer.Color
  deriving DecidableEq, Repr

instance tracksFintype : Fintype Tracks where
  elems := (Finset.univ : Finset (Mark × Mark × Mark × Mazoyer.Color)).image
    fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  complete p := by
    rcases p with ⟨w, l, r, f⟩
    exact Finset.mem_image.mpr ⟨(w, l, r, f), Finset.mem_univ _, rfl⟩

@[ext] structure State (Γ Λ : Type*) where
  phase : Phase
  label : LocalSystem.Label Γ Λ
  tracks : Tracks
  deriving DecidableEq

noncomputable instance stateFintype {Γ Λ : Type*} [Fintype Γ] [Fintype Λ] :
    Fintype (State Γ Λ) := by
  classical
  exact
    { elems := (Finset.univ : Finset (Phase × LocalSystem.Label Γ Λ × Tracks)).image
        fun p => ⟨p.1, p.2.1, p.2.2⟩
      complete := by
        rintro ⟨p, l, t⟩
        exact Finset.mem_image.mpr ⟨(p, l, t), Finset.mem_univ _, rfl⟩ }

def coarse : Phase → CausalLocalSystem.Stage
  | .initial => .initial
  | .running | .verification => .running
  | .terminal => .terminal

def project {Γ Λ : Type*} (s : State Γ Λ) : CausalLocalSystem.State Γ Λ :=
  (coarse s.phase, s.label)

def initial {Γ Λ : Type*} (s : State Γ Λ) : Bool := s.phase == .initial

def terminal {Γ Λ : Type*} (s : State Γ Λ) : Bool := s.phase == .terminal

def seed {Γ Λ : Type*} (s : State Γ Λ) : Bool := CausalLocalSystem.seed (project s)

def IsLeft {Γ Λ : Type*} : LocalSystem.Label Γ Λ → Prop
  | .leftWall => True | _ => False

def IsRight {Γ Λ : Type*} : LocalSystem.Label Γ Λ → Prop
  | .rightWall => True | _ => False

def staticWork {Γ : Type*} : StaticInput.Symbol Γ → Mark
  | .before => .pre
  | .start _ => .head
  | _ => .post

def staticRightClock {Γ : Type*} : StaticInput.Symbol Γ → Mark
  | .before | .start _ | .input _ => .pre
  | .finish => .head
  | .after => .post

def terminalTag : Mark → ResetGrammar.Tag
  | .pre => .pre | .head => .halt | .post => .post

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def workCell (s : State Γ Λ) : Cell Γ Λ := (LocalSystem.dynamicPart s.label).2

def HeadRunning (M : TM0.Machine Γ Λ) (s : State Γ Λ) : Prop :=
  ∀ q, (workCell s).2 = some q → M q (workCell s).1 ≠ none

def HeadHalted (M : TM0.Machine Γ Λ) (s : State Γ Λ) : Prop :=
  ∀ q, (workCell s).2 = some q → M q (workCell s).1 = none

/-- Inactive auxiliary records have one fixed value.  The position grammar
is also checked during initialization, where it reads the frozen input. -/
def Unary (M : TM0.Machine Γ Λ) (s : State Γ Λ) : Prop :=
  (match s.label with
   | .leftWall => s.tracks.work = .pre ∧ s.tracks.leftClock = .pre ∧ s.tracks.rightClock = .pre
   | .rightWall => s.tracks.work = .post ∧ s.tracks.leftClock = .post ∧ s.tracks.rightClock = .post
   | .cell st d =>
     match s.phase with
     | .initial => s.tracks.work = staticWork st ∧ s.tracks.rightClock = staticRightClock st
     | _ => (s.tracks.work = .head ↔ d.2.2 ≠ none)) ∧
  (match s.phase with
   | .initial | .running => s.tracks.fire = .L
   | .verification => s.tracks.fire ≠ .F ∧ HeadHalted M s
   | .terminal => s.tracks.fire = .F ∧ HeadHalted M s)

/-- A position grammar is checked on each real wall segment; the seam
between a right wall and the next left wall resets the order. -/
def TrackPair (pick : Tracks → Mark) (a b : State Γ Λ) : Prop :=
  match a.label, b.label with
  | .leftWall, .cell _ _ => PositionTrack.Starts (pick b.tracks)
  | .cell _ _, .rightWall => PositionTrack.Ends (pick a.tracks)
  | .cell _ _, .cell _ _ => PositionTrack.Adjacent (pick a.tracks) (pick b.tracks)
  | .rightWall, .leftWall => True
  | _, _ => False

/-- The left clock initially lies immediately before Start.  In particular
there must be at least one actual blank Before cell. -/
def InitialClockPair (a b : State Γ Λ) : Prop :=
  a.phase = .initial →
    match a.label, b.label with
    | .leftWall, .cell .before _ => True
    | .leftWall, _ => False
    | .cell .before _, .cell (.start _) _ => a.tracks.leftClock = .head
    | .cell .before _, .cell .before _ => a.tracks.leftClock = .pre
    | .cell .before _, _ => False
    | .cell _ _, _ => a.tracks.leftClock = .post
    | .rightWall, _ => True

def Horizontal (M : TM0.Machine Γ Λ) (a b : State Γ Λ) : Prop :=
  a.phase = b.phase ∧ CausalLocalSystem.Horizontal M (project a) (project b) ∧
    Unary M a ∧ Unary M b ∧
    TrackPair Tracks.work a b ∧ TrackPair Tracks.leftClock a b ∧
    TrackPair Tracks.rightClock a b ∧ InitialClockPair a b

/-- At a nonhalting work step, the exact new head cell decides the new head
mark.  A departing head leaves pre or post according to its true direction. -/
def workMarkNext (M : TM0.Machine Γ Λ) (l a r : State Γ Λ) : Mark :=
  if (localRule M (workCell l) (workCell a) (workCell r)).2.isSome then .head
  else if a.tracks.work = .head then
    match (workCell a).2 with
    | some q => match M q (workCell a).1 with
      | some (_, .move .left) => .post
      | _ => .pre
    | none => .pre
  else a.tracks.work

/-- The finite list implementation uses L on the exterior of the left wall
and G on the exterior of the right wall, exactly as in the proved synchronizer. -/
def fireNext (l a r : State Γ Λ) : Mazoyer.Color :=
  Mazoyer.transition
    (match a.label with | .leftWall => .L | _ => l.tracks.fire)
    a.tracks.fire
    (match a.label with | .rightWall => .G | _ => r.tracks.fire)

def launchColor : LocalSystem.Label Γ Λ → Mazoyer.Color
  | .leftWall => .G | _ => .L

/-- Freeze exact work and input data, changing only the terminal head tags. -/
def freezeLabel (p : Phase) (m : Mark) : LocalSystem.Label Γ Λ → LocalSystem.Label Γ Λ
  | .cell st d => .cell st (if p = .terminal then (terminalTag m, d.2) else d)
  | .leftWall => .leftWall
  | .rightWall => .rightWall

def ClockEnds (l a r : State Γ Λ) : Prop :=
  (a.tracks.leftClock = .head → IsLeft l.label) ∧
    (a.tracks.rightClock = .head → IsRight r.label)

def AuxiliaryEvolution (M : TM0.Machine Γ Λ) (l a r b : State Γ Λ) : Prop :=
  match a.phase with
  | .initial => b.phase = .running ∧ b.tracks = a.tracks
  | .running =>
    (b.phase = .running ∧ HeadRunning M a ∧
      b.tracks.work = (match a.label with
        | .leftWall => .pre | .rightWall => .post | _ => workMarkNext M l a r) ∧
      b.tracks.leftClock = (match a.label with
        | .leftWall => .pre | .rightWall => .post
        | _ => PositionTrack.leftLocal a.tracks.leftClock r.tracks.leftClock) ∧
      b.tracks.rightClock = (match a.label with
        | .leftWall => .pre | .rightWall => .post
        | _ => PositionTrack.rightLocal l.tracks.rightClock a.tracks.rightClock) ∧
      b.tracks.fire = .L) ∨
    (b.phase = .verification ∧ HeadHalted M a ∧ ClockEnds l a r ∧
      b.label = a.label ∧ b.tracks.work = a.tracks.work ∧
      b.tracks.leftClock = a.tracks.leftClock ∧ b.tracks.rightClock = a.tracks.rightClock ∧
      b.tracks.fire = launchColor a.label)
  | .verification =>
    b.phase = (if fireNext l a r = .F then .terminal else .verification) ∧
      b.label = freezeLabel b.phase a.tracks.work a.label ∧
      b.tracks.work = a.tracks.work ∧ b.tracks.leftClock = a.tracks.leftClock ∧
      b.tracks.rightClock = a.tracks.rightClock ∧ b.tracks.fire = fireNext l a r
  | .terminal => False

/-- The actual product transition table includes the previously proved TM0
transition, rather than assuming that the new fields simulate it. -/
def Evolution (M : TM0.Machine Γ Λ) (l a r b : State Γ Λ) : Prop :=
  CausalLocalSystem.Evolution M (project l) (project a) (project r) (project b) ∧
    AuxiliaryEvolution M l a r b

theorem horizontal_project (M : TM0.Machine Γ Λ) {a b : State Γ Λ}
    (h : Horizontal M a b) : CausalLocalSystem.Horizontal M (project a) (project b) := h.2.1

theorem evolution_project (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (h : Evolution M l a r b) :
    CausalLocalSystem.Evolution M (project l) (project a) (project r) (project b) := h.1

theorem terminal_no_successor (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (ha : a.phase = .terminal) : ¬Evolution M l a r b := by
  intro h
  simpa [AuxiliaryEvolution, ha] using h.2

/-- The verification transition is functional even on unreachable auxiliary
records.  No initialization hypothesis is used. -/
theorem verification_deterministic (M : TM0.Machine Γ Λ) {l a r b c : State Γ Λ}
    (ha : a.phase = .verification) (hb : Evolution M l a r b) (hc : Evolution M l a r c) : b = c := by
  have hb' := hb.2
  have hc' := hc.2
  simp only [AuxiliaryEvolution, ha] at hb' hc'
  have hp : b.phase = c.phase := hb'.1.trans hc'.1.symm
  have hl : b.label = c.label := by rw [hb'.2.1, hc'.2.1, hp]
  have ht : b.tracks = c.tracks := by
    apply Tracks.ext
    · exact hb'.2.2.1.trans hc'.2.2.1.symm
    · exact hb'.2.2.2.1.trans hc'.2.2.2.1.symm
    · exact hb'.2.2.2.2.1.trans hc'.2.2.2.2.1.symm
    · exact hb'.2.2.2.2.2.trans hc'.2.2.2.2.2.symm
  exact State.ext hp hl ht

section Tables
variable [Fintype Γ] [Fintype Λ]

noncomputable def horizontalTable (M : TM0.Machine Γ Λ) : Finset (Fin 2 → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w => Horizontal M (w 0) (w 1)

noncomputable def transitionTable (M : TM0.Machine Γ Λ) : Finset (Fin 4 → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w => Evolution M (w 0) (w 1) (w 2) (w 3)

noncomputable def prefixTable (input : List Γ) :
    Finset (Fin ((CausalLocalSystem.inputSymbols input).length + 1) → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w => (fun i => project (w i)) ∈ CausalLocalSystem.prefixTable input

@[simp] theorem mem_horizontalTable (M : TM0.Machine Γ Λ) (w : Fin 2 → State Γ Λ) :
    w ∈ horizontalTable M ↔ Horizontal M (w 0) (w 1) := by
  classical
  simp [horizontalTable]

@[simp] theorem mem_transitionTable (M : TM0.Machine Γ Λ) (w : Fin 4 → State Γ Λ) :
    w ∈ transitionTable M ↔ Evolution M (w 0) (w 1) (w 2) (w 3) := by
  classical
  simp [transitionTable]

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem mem_prefixTable (input : List Γ)
    (w : Fin ((CausalLocalSystem.inputSymbols input).length + 1) → State Γ Λ) :
    w ∈ prefixTable input ↔ (fun i => project (w i)) ∈ CausalLocalSystem.prefixTable input := by
  classical
  simp [prefixTable]
end Tables

/-- Read the genuine old machine frame from any actual product wall frame. -/
structure Frame (M : TM0.Machine Γ Λ) (n : ℕ) where
  label : Fin (n + 2) → State Γ Λ
  left_wall : (label 0).label = .leftWall
  right_wall : (label (Fin.last (n + 1))).label = .rightWall
  interior : ∀ i : Fin n, ∃ s d, (label (LocalSystem.centerIndex i)).label = .cell s d
  horizontal : ∀ i : Fin (n + 1), Horizontal M (label i.castSucc) (label i.succ)

namespace Frame
variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

def projectFrame : CausalLocalSystem.Frame M n where
  label := fun i => project (F.label i)
  left_wall := F.left_wall
  right_wall := F.right_wall
  interior := F.interior
  horizontal := fun i => horizontal_project M (F.horizontal i)

def phase : Phase := (F.label 0).phase

theorem phase_eq (i : Fin (n + 2)) : (F.label i).phase = F.phase := by
  refine Fin.induction rfl (fun j ih => ?_) i
  exact (F.horizontal j).1.symm.trans ih

@[simp] theorem project_phase : F.projectFrame.phase = coarse F.phase := rfl

theorem project_evolution (G : Frame M n)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) :
    ∀ i : Fin n, CausalLocalSystem.Evolution M
      (F.projectFrame.label (LocalSystem.leftIndex i))
      (F.projectFrame.label (LocalSystem.centerIndex i))
      (F.projectFrame.label (LocalSystem.rightIndex i))
      (G.projectFrame.label (LocalSystem.centerIndex i)) := fun i => evolution_project M (h i)

end Frame

end TuranUniversality.Computation.ClockedLocalSystem
