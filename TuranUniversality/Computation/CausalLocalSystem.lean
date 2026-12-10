module

public import TuranUniversality.Computation.CausalRun
public import TuranUniversality.Computation.FrameConstruction

/-!
# Concrete finite tables for causal machine wall frames

The alphabet is a three-stage decoration of the already verified finite
wall/static/machine alphabet.  Horizontal checks synchronize the stage and
enforce its exact dynamic records.  Vertical checks use the actual TM0
radius-one simulation and delete every transition from the terminal stage.

The main soundness theorem reads these tables on a finite sequence of wall
frames, checks the prescribed static input prefixes, and concludes ordinary
machine halting.  No machine-correctness field is part of the input.
-/

@[expose] public section

namespace TuranUniversality.Computation.CausalLocalSystem

open Turing Cellular ResetGrammar ResetProtocol

inductive Stage where
  | initial
  | running
  | terminal
  deriving DecidableEq

instance : Fintype Stage where
  elems := {.initial, .running, .terminal}
  complete s := by cases s <;> simp

abbrev State (Γ Λ : Type*) := Stage × LocalSystem.Label Γ Λ

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def initial (s : State Γ Λ) : Bool := s.1 == .initial
def terminal (s : State Γ Λ) : Bool := s.1 == .terminal

/-- A Start record is an eligible seed only in the initial stage. -/
def seed (s : State Γ Λ) : Bool :=
  match s with
  | (.initial, .cell (.start _) _) => true
  | _ => false

/-- Walls carry the common stage; interior records have the prescribed
initial/running/terminal dynamic phase. -/
def Consistent (s : State Γ Λ) : Prop :=
  match s.2 with
  | .cell _ d => match s.1 with
    | .initial => d = initialSymbol
    | .running => d.1 = .running
    | .terminal => d.1 = .pre ∨ d.1 = .halt ∨ d.1 = .post
  | _ => True

def Advance : Stage → Stage → Prop
  | .initial, .running => True
  | .running, .running => True
  | .running, .terminal => True
  | _, _ => False

def Horizontal (M : TM0.Machine Γ Λ) (a b : State Γ Λ) : Prop :=
  a.1 = b.1 ∧ Consistent a ∧ Consistent b ∧ LocalSystem.Horizontal M a.2 b.2

/-- The fixed concrete transition test, including stage progression. -/
def Evolution (M : TM0.Machine Γ Λ) (l a r b : State Γ Λ) : Prop :=
  Advance a.1 b.1 ∧ LocalSystem.Evolution M l.2 a.2 r.2 b.2

theorem advance_active {a b : Stage} (h : Advance a b) :
    a = .initial ∨ a = .running := by
  cases a <;> cases b <;> simp_all [Advance]

omit [Inhabited Λ] in
theorem consistent_active {a : State Γ Λ} (hc : Consistent a)
    (ha : a.1 = .initial ∨ a.1 = .running) :
    CausalRun.Active (LocalSystem.dynamicPart a.2) := by
  rcases a with ⟨stage, label⟩
  cases label with
  | leftWall => exact Or.inr rfl
  | rightWall => exact Or.inr rfl
  | cell s d =>
    rcases ha with hs | hs
    · change stage = .initial at hs
      subst stage
      exact Or.inl (congrArg Prod.fst hc)
    · change stage = .running at hs
      subst stage
      exact Or.inr hc

section Tables

variable [Fintype Γ] [Fintype Λ]

/-- Literal enumeration of the fixed horizontal machine table. -/
noncomputable def horizontalTable (M : TM0.Machine Γ Λ) : Finset (Fin 2 → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w => Horizontal M (w 0) (w 1)

/-- Literal enumeration of all old-left/old-center/old-right/new-center
tuples accepted by the actual machine transition test. -/
noncomputable def transitionTable (M : TM0.Machine Γ Λ) : Finset (Fin 4 → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w => Evolution M (w 0) (w 1) (w 2) (w 3)

@[simp] theorem mem_horizontalTable (M : TM0.Machine Γ Λ) (w : Fin 2 → State Γ Λ) :
    w ∈ horizontalTable M ↔ Horizontal M (w 0) (w 1) := by
  classical
  simp [horizontalTable]

@[simp] theorem mem_transitionTable (M : TM0.Machine Γ Λ) (w : Fin 4 → State Γ Λ) :
    w ∈ transitionTable M ↔ Evolution M (w 0) (w 1) (w 2) (w 3) := by
  classical
  simp [transitionTable]

def inputSymbols (input : List Γ) : List (StaticInput.Symbol Γ) :=
  StaticInput.inputWord input ++ [.finish]

/-- The input-dependent table checks the exact encoded input at an initial
Start record, including its final delimiter.  The last window position is
unused, so every check has a positive horizontal path shape. -/
noncomputable def prefixTable (input : List Γ) :
    Finset (Fin ((inputSymbols input).length + 1) → State Γ Λ) := by
  classical
  exact Finset.univ.filter fun w =>
    (w 0).1 = .initial → LocalSystem.IsStart (w 0).2 →
      ∀ j : Fin (inputSymbols input).length,
        LocalSystem.staticPart (w j.castSucc).2 = some ((inputSymbols input).get j)

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem mem_prefixTable (input : List Γ)
    (w : Fin ((inputSymbols input).length + 1) → State Γ Λ) :
    w ∈ prefixTable input ↔
      ((w 0).1 = .initial → LocalSystem.IsStart (w 0).2 →
        ∀ j : Fin (inputSymbols input).length,
          LocalSystem.staticPart (w j.castSucc).2 = some ((inputSymbols input).get j)) := by
  classical
  simp [prefixTable]

end Tables

/-- A wall interval carrying the actual staged local horizontal table. -/
structure Frame (M : TM0.Machine Γ Λ) (n : ℕ) where
  label : Fin (n + 2) → State Γ Λ
  left_wall : (label 0).2 = .leftWall
  right_wall : (label (Fin.last (n + 1))).2 = .rightWall
  interior : ∀ i : Fin n, ∃ s d, (label (LocalSystem.centerIndex i)).2 = .cell s d
  horizontal : ∀ i : Fin (n + 1), Horizontal M (label i.castSucc) (label i.succ)

namespace Frame

variable {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)

/-- Forget the stage only after all its actual horizontal checks are kept. -/
def toFrame : LocalSystem.Frame M n where
  label := fun i => (F.label i).2
  left_wall := F.left_wall
  right_wall := F.right_wall
  interior := F.interior
  horizontal := fun i => (F.horizontal i).2.2.2

def phase : Stage := (F.label 0).1

theorem phase_eq (i : Fin (n + 2)) : (F.label i).1 = F.phase := by
  refine Fin.induction rfl (fun j ih => ?_) i
  exact (F.horizontal j).1.symm.trans ih

theorem consistent (i : Fin n) : Consistent (F.label (LocalSystem.centerIndex i)) := by
  have h := (F.horizontal ⟨i.val + 1, by omega⟩).2.1
  exact h

theorem initial_dynamic (h : F.phase = .initial) : F.toFrame.dynamic = initialRow n := by
  funext i
  have hc := F.consistent i
  change Consistent ((F.label (LocalSystem.centerIndex i)).1,
    F.toFrame.label (LocalSystem.centerIndex i)) at hc
  rw [F.toFrame.cell_at, F.phase_eq, h] at hc
  exact hc

theorem terminal_dynamic (h : F.phase = .terminal) : IsReset F.toFrame.dynamic := by
  rcases admissible_cases M F.toFrame.dynamic_admissible with hini | ⟨r, hrun⟩ | hreset
  · let i : Fin n := ⟨0, F.toFrame.width_pos⟩
    have hc := F.consistent i
    change Consistent ((F.label (LocalSystem.centerIndex i)).1,
      F.toFrame.label (LocalSystem.centerIndex i)) at hc
    rw [F.toFrame.cell_at, F.phase_eq, h] at hc
    simp [Consistent, hini, initialRow, initialSymbol] at hc
  · let i : Fin n := ⟨0, F.toFrame.width_pos⟩
    have hc := F.consistent i
    change Consistent ((F.label (LocalSystem.centerIndex i)).1,
      F.toFrame.label (LocalSystem.centerIndex i)) at hc
    rw [F.toFrame.cell_at, F.phase_eq, h] at hc
    simp [Consistent, hrun, runningRow] at hc
  · exact hreset

/-- Every present local transition in the staged wall frame gives an
actual causal machine step on its finite interior tuple. -/
theorem step (G : Frame M n)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) :
    CausalRun.Step M (fun i => StaticInput.frozen (F.toFrame.static i))
      F.toFrame.dynamic G.toFrame.dynamic := by
  apply (CausalRun.step_iff M _ _ _).mpr
  refine ⟨F.toFrame.step G.toFrame (fun i => (h i).2), ?_⟩
  intro i
  exact consistent_active (F.consistent i) (advance_active (h i).1)

theorem static_eq_of_evolution (G : Frame M n)
    (h : ∀ i : Fin n, Evolution M (F.label (LocalSystem.leftIndex i))
      (F.label (LocalSystem.centerIndex i)) (F.label (LocalSystem.rightIndex i))
      (G.label (LocalSystem.centerIndex i))) : G.toFrame.static = F.toFrame.static :=
  F.toFrame.static_eq_of_evolution G.toFrame (fun i => (h i).2)

/-- The concrete Start-prefix checks on the horizontal cycle force the
exact specified initial tape, including absence of an early right wall. -/
theorem input_valid (input : List Γ)
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart (F.label i).2 →
      ∀ j : ℕ, j < (inputSymbols input).length →
        LocalSystem.staticPart (F.label ((finRotate (n + 2))^[j] i)).2 =
          (inputSymbols input)[j]?) :
    StaticInput.Valid input (List.ofFn F.toFrame.static) := by
  refine ⟨F.toFrame.static_accepted, ?_⟩
  apply (StaticInput.prefixCheck_positions input _).mpr
  intro i a hstart
  have hi : i < n := by
    by_contra hnot
    have hnone : (List.ofFn F.toFrame.static)[i]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hnot)
    rw [hnone] at hstart
    cases hstart
  have hsi : F.toFrame.static ⟨i, hi⟩ = .start a := by
    have hli : i < (List.ofFn F.toFrame.static).length := by simpa using hi
    rw [List.getElem?_eq_getElem hli] at hstart
    simpa only [List.getElem_ofFn, Option.some.injEq] using hstart
  have htrigger : LocalSystem.IsStart (F.label (LocalSystem.centerIndex ⟨i, hi⟩)).2 := by
    change LocalSystem.IsStart (F.toFrame.label (LocalSystem.centerIndex ⟨i, hi⟩))
    rw [F.toFrame.cell_at, hsi]
    trivial
  have hpf := hprefix (LocalSystem.centerIndex ⟨i, hi⟩) htrigger
  have hfit : i + (inputSymbols input).length ≤ n := by
    by_contra hnot
    have hj : n - i < (inputSymbols input).length := by omega
    have hh := hpf (n - i) hj
    have hrot : (finRotate (n + 2))^[n - i] (LocalSystem.centerIndex ⟨i, hi⟩) =
        Fin.last (n + 1) := by
      rw [finRotate_iterate_of_lt _ _ (by simp only [LocalSystem.centerIndex]; omega)]
      apply Fin.ext
      simp only [LocalSystem.centerIndex, Fin.val_last]
      omega
    rw [hrot, F.right_wall] at hh
    simp only [LocalSystem.staticPart, List.getElem?_eq_getElem hj] at hh
    cases hh
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have hj' : j < (inputSymbols input).length := hj
  have hij : i + j < n := by omega
  have hh := hpf j hj'
  have hrot : (finRotate (n + 2))^[j] (LocalSystem.centerIndex ⟨i, hi⟩) =
      LocalSystem.centerIndex ⟨i + j, hij⟩ := by
    rw [finRotate_iterate_of_lt _ _ (by simp only [LocalSystem.centerIndex]; omega)]
    apply Fin.ext
    simp only [LocalSystem.centerIndex]
    omega
  rw [hrot] at hh
  change LocalSystem.staticPart (F.toFrame.label (LocalSystem.centerIndex ⟨i+j, hij⟩)) = _ at hh
  rw [F.toFrame.cell_at] at hh
  simp only [LocalSystem.staticPart, List.getElem?_eq_getElem hj', Option.some.injEq] at hh
  rw [List.getElem?_drop]
  have hli : i + j < (List.ofFn F.toFrame.static).length := by simpa using hij
  rw [List.getElem?_eq_getElem hli]
  simpa only [List.getElem_ofFn, inputSymbols] using congrArg some hh

/-- The same exact-input theorem for a frame cut from an actual horizontal
row.  Only forward coordinates are used, so a prefix cannot silently jump
over this segment's right wall into a neighboring wall segment. -/
theorem input_valid_of_forward (input : List Γ) (row : ℕ → State Γ Λ)
    (hrow : ∀ i : Fin (n + 2), row i.val = F.label i)
    (hprefix : ∀ i : ℕ, LocalSystem.IsStart (row i).2 →
      ∀ j : ℕ, j < (inputSymbols input).length →
        LocalSystem.staticPart (row (i + j)).2 = (inputSymbols input)[j]?) :
    StaticInput.Valid input (List.ofFn F.toFrame.static) := by
  refine ⟨F.toFrame.static_accepted, ?_⟩
  apply (StaticInput.prefixCheck_positions input _).mpr
  intro i a hstart
  have hi : i < n := by
    by_contra hnot
    have hnone : (List.ofFn F.toFrame.static)[i]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hnot)
    rw [hnone] at hstart
    cases hstart
  have hsi : F.toFrame.static ⟨i, hi⟩ = .start a := by
    have hli : i < (List.ofFn F.toFrame.static).length := by simpa using hi
    rw [List.getElem?_eq_getElem hli] at hstart
    simpa only [List.getElem_ofFn, Option.some.injEq] using hstart
  have hcell (k : Fin n) : (row (k.val + 1)).2 =
      .cell (F.toFrame.static k) (F.toFrame.dynamic k) := by
    have heq := hrow (LocalSystem.centerIndex k)
    exact (congrArg Prod.snd heq).trans (F.toFrame.cell_at k)
  have htrigger : LocalSystem.IsStart (row (i + 1)).2 := by
    rw [hcell ⟨i, hi⟩, hsi]
    trivial
  have hpf := hprefix (i + 1) htrigger
  have hfit : i + (inputSymbols input).length ≤ n := by
    by_contra hnot
    have hj : n - i < (inputSymbols input).length := by omega
    have hh := hpf (n - i) hj
    have hij : i + 1 + (n - i) = n + 1 := by omega
    have hwall : (row (n + 1)).2 = .rightWall :=
      (congrArg Prod.snd (hrow (Fin.last (n + 1)))).trans F.right_wall
    rw [hij, hwall] at hh
    simp only [LocalSystem.staticPart, List.getElem?_eq_getElem hj] at hh
    cases hh
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have hj' : j < (inputSymbols input).length := hj
  have hij : i + j < n := by omega
  have hh := hpf j hj'
  have hpos : i + 1 + j = (i + j) + 1 := by omega
  rw [hpos, hcell ⟨i+j, hij⟩] at hh
  simp only [LocalSystem.staticPart, List.getElem?_eq_getElem hj', Option.some.injEq] at hh
  rw [List.getElem?_drop]
  have hli : i + j < (List.ofFn F.toFrame.static).length := by simpa using hij
  rw [List.getElem?_eq_getElem hli]
  simpa only [List.getElem_ofFn, inputSymbols] using congrArg some hh

end Frame

/-- A finite path of actual wall-frame transition checks, from the initial
stage to the terminal stage, forces ordinary machine halting on the exact
input prescribed by the finite Start-prefix table. -/
theorem trace_halts_of_valid (M : TM0.Machine Γ Λ) (input : List Γ) {n T : ℕ} (hT : 0 < T)
    (rows : Fin (T + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hTlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, ∀ i : Fin n,
      Evolution M ((rows t.castSucc).label (LocalSystem.leftIndex i))
        ((rows t.castSucc).label (LocalSystem.centerIndex i))
        ((rows t.castSucc).label (LocalSystem.rightIndex i))
        ((rows t.succ).label (LocalSystem.centerIndex i)))
    (hvalid : StaticInput.Valid input (List.ofFn (rows 0).toFrame.static)) :
    (TM0.eval M input).Dom := by
  have hstatic (t : Fin (T + 1)) : (rows t).toFrame.static = (rows 0).toFrame.static := by
    refine Fin.induction rfl (fun j ih => ?_) t
    exact ((rows j.castSucc).static_eq_of_evolution _ (hstep j)).trans ih
  let frozen : FiniteRow n Γ Λ := fun i => StaticInput.frozen ((rows 0).toFrame.static i)
  have hs (t : Fin T) : CausalRun.Step M frozen
      (rows t.castSucc).toFrame.dynamic (rows t.succ).toFrame.dynamic := by
    have h := (rows t.castSucc).step _ (hstep t)
    rw [hstatic] at h
    exact h
  have hp (t : Fin (T + 1)) : 0 < t.val →
      Relation.TransGen (CausalRun.Step M frozen)
        (rows 0).toFrame.dynamic (rows t).toFrame.dynamic := by
    refine Fin.induction (by simp) (fun j ih _ => ?_) t
    by_cases hj : j.val = 0
    · have heq : j.castSucc = (0 : Fin (T + 1)) := Fin.ext hj
      exact heq ▸ Relation.TransGen.single (hs j)
    · exact (ih (by simp only [Fin.val_castSucc]; omega)).tail (hs j)
  have hpath := hp (Fin.last T) hT
  rw [(rows 0).initial_dynamic h0] at hpath
  exact CausalRun.finite_valid_accepts_halts M input (rows 0).toFrame.static
    hvalid
    ⟨(rows (Fin.last T)).toFrame.dynamic, (rows (Fin.last T)).terminal_dynamic hTlast, hpath⟩

/-- The fully local form: exact finite prefix checks supply the static
input premise of the machine simulation theorem. -/
theorem trace_halts (M : TM0.Machine Γ Λ) (input : List Γ) {n T : ℕ} (hT : 0 < T)
    (rows : Fin (T + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hTlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, ∀ i : Fin n,
      Evolution M ((rows t.castSucc).label (LocalSystem.leftIndex i))
        ((rows t.castSucc).label (LocalSystem.centerIndex i))
        ((rows t.castSucc).label (LocalSystem.rightIndex i))
        ((rows t.succ).label (LocalSystem.centerIndex i)))
    (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).2 →
      ∀ j : ℕ, j < (inputSymbols input).length →
        LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).2 =
          (inputSymbols input)[j]?) :
    (TM0.eval M input).Dom :=
  trace_halts_of_valid M input hT rows h0 hTlast hstep
    ((rows 0).input_valid input hprefix)

end TuranUniversality.Computation.CausalLocalSystem
