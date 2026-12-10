module

public import TuranUniversality.StructuralThree.StructuralInputCylinder
public import TuranUniversality.Computation.CausalWallExtraction
public import TuranUniversality.Computation.ClockedFrames

/-!
# Genuine machine readback for the finite clock and firing-squad product

The actual declared states belong to the full product alphabet.  Their
noninjective projection is applied to the actual cyclic rows, not to physical
kinds.  Concrete product table avoidance supplies each projected transition.
A seed forces its own wall interval and exact input, yielding true TM0 halting.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedMachineSemantics

open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralLegalCylinder StructuralMachineWindows
  CausalWindowGrammar

universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "MachineState" => CausalLocalSystem.State Γ Λ
local notation "ProductState" => ClockedLocalSystem.State Γ Λ
local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

noncomputable def horizontalRule (M : TM0.Machine Γ Λ) :
    StructuralWindowCompiler.Rule (Kind ProductState term) :=
  stateRule term (prefixWindow 1) (ClockedLocalSystem.horizontalTable M)

noncomputable def machineTransitionRule (M : TM0.Machine Γ Λ) :
    StructuralWindowCompiler.Rule (Kind ProductState term) :=
  transitionRule term (ClockedLocalSystem.transitionTable M)

noncomputable def machinePrefixRule (input : List Γ) :
    StructuralWindowCompiler.Rule (Kind ProductState term) :=
  stateRule term (prefixWindow (CausalLocalSystem.inputSymbols input).length)
    (ClockedLocalSystem.prefixTable input)

/-- All supplied machine windows have now been replaced by the concrete
finite interpreter tables.  Only the exact input prefix depends on input. -/
noncomputable def tableRules (M : TM0.Machine Γ Λ) (input : List Γ) :
    List (StructuralWindowCompiler.Rule (Kind ProductState term)) :=
  [horizontalRule M, machineTransitionRule M, machinePrefixRule input]

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed P E block H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input) H hH)
    S hcover x p c b)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E block (tableRules M input) H hH

/-- Actual singleton-declared product states on the extracted cylinder. -/
noncomputable def rawRow (t : Fin (C.cylinder.height + 1)) (i : ℕ) : ProductState :=
  StructuralInputCylinder.rowState term init mark P E block (tableRules M input)
    H hH S hcover C t i

/-- Project the actual row; no injectivity of this alphabet map is asserted. -/
noncomputable def actualRow (t : Fin (C.cylinder.height + 1)) (i : ℕ) : MachineState :=
  ClockedLocalSystem.project (rawRow M input P E block H hH S hcover C t i)

local notation "row" => actualRow M input P E block H hH S hcover C

theorem row_periodic (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    row t (i + C.cylinder.width) = row t i :=
  congrArg ClockedLocalSystem.project
    (StructuralInputCylinder.rowState_periodic term init mark P E block (tableRules M input)
      H hH S hcover C t i)

theorem initial_stage (i : ℕ) : (row 0 i).1 = .initial := by
  have h := StructuralInputCylinder.initial_rowState term init mark P E block
    (tableRules M input) H hH S hcover C i
  have hs : (rawRow M input P E block H hH S hcover C 0 i).phase = .initial := by
    simpa only [rawRow, ClockedLocalSystem.initial, beq_iff_eq] using h
  change ClockedLocalSystem.coarse (rawRow M input P E block H hH S hcover C 0 i).phase = _
  rw [hs]
  rfl

theorem terminal_stage (i : ℕ) :
    (row (Fin.last C.cylinder.height) i).1 = .terminal := by
  have h := StructuralInputCylinder.terminal_rowState term init mark P E block
    (tableRules M input) H hH S hcover C i
  have hs : (rawRow M input P E block H hH S hcover C (Fin.last C.cylinder.height) i).phase = .terminal := by
    simpa only [rawRow, ClockedLocalSystem.terminal, beq_iff_eq] using h
  change ClockedLocalSystem.coarse
    (rawRow M input P E block H hH S hcover C (Fin.last C.cylinder.height) i).phase = _
  rw [hs]
  rfl

theorem height_pos : 0 < C.cylinder.height := by
  by_contra hn
  have hz : C.cylinder.height = 0 := by omega
  have heq : Fin.last C.cylinder.height = (0 : Fin (C.cylinder.height + 1)) := Fin.ext hz
  have ht := terminal_stage M input P E block H hH S hcover C 0
  rw [heq, initial_stage M input P E block H hH S hcover C] at ht
  cases ht

/-- The actual complete horizontal row obeys the concrete machine grammar. -/
theorem row_horizontal (t : Fin (C.cylinder.height + 1)) (offset : ℕ) :
    CausalLocalSystem.Horizontal M (row t offset) (row t (offset + 1)) := by
  have hRule : horizontalRule M ∈ tableRules M input := by simp [tableRules]
  have h := prefix_legal term init mark P E block H hC S hcover C 1
    (liftedTable term (ClockedLocalSystem.horizontalTable M))
    (StructuralWindowCompiler.window_free term init mark P E block (tableRules M input)
      H hH (horizontalRule M) hRule) t offset
  have ht := (mem_liftedTable term (ClockedLocalSystem.horizontalTable M)
    (fun i : Fin 2 => rawRow M input P E block H hH S hcover C t (offset + i.val))).mp h
  exact ClockedLocalSystem.horizontal_project M
    (by simpa using (ClockedLocalSystem.mem_horizontalTable M _).mp ht)

/-- Each actual pair of successive rows obeys the fixed ordinary-machine
local transition test, read from its present H/V certificates. -/
theorem row_evolution (t : Fin C.cylinder.height) (offset : ℕ) :
    CausalLocalSystem.Evolution M (row t.castSucc offset)
      (row t.castSucc (offset + 1)) (row t.castSucc (offset + 2))
      (row t.succ (offset + 1)) := by
  have hRule : machineTransitionRule M ∈ tableRules M input := by simp [tableRules]
  have h := StructuralInputCylinder.transition_trace term init mark P E block
    (tableRules M input) H hH S hcover C (ClockedLocalSystem.transitionTable M)
    hRule t offset
  exact ClockedLocalSystem.evolution_project M
    (by simpa [actualRow, rawRow] using (ClockedLocalSystem.mem_transitionTable M _).mp h)

/-- Reindex the radius-one update to any actual center, including zero.
Finite horizontal periodicity supplies its predecessor. -/
theorem centered_evolution (t : Fin C.cylinder.height) (i : ℕ) :
    ∃ l r : MachineState, CausalLocalSystem.Evolution M l (row t.castSucc i) r (row t.succ i) := by
  have h := row_evolution M input P E block H hH S hcover C t (i + C.cylinder.width - 1)
  have hi : i + C.cylinder.width - 1 + 1 = i + C.cylinder.width := by
    have hw := C.cylinder.width_pos
    omega
  rw [hi, row_periodic, row_periodic] at h
  exact ⟨_, _, h⟩

theorem left_wall_time (i : ℕ) (hi : (row 0 i).2 = .leftWall)
    (t : Fin (C.cylinder.height + 1)) : (row t i).2 = .leftWall := by
  refine Fin.induction hi (fun j ih => ?_) t
  obtain ⟨l, r, h⟩ := centered_evolution M input P E block H hH S hcover C j i
  have he := h.2
  simpa only [ih, LocalSystem.Evolution] using he

theorem right_wall_time (i : ℕ) (hi : (row 0 i).2 = .rightWall)
    (t : Fin (C.cylinder.height + 1)) : (row t i).2 = .rightWall := by
  refine Fin.induction hi (fun j ih => ?_) t
  obtain ⟨l, r, h⟩ := centered_evolution M input P E block H hH S hcover C j i
  have he := h.2
  simpa only [ih, LocalSystem.Evolution] using he

/-- Actual vertical windows preserve the exact static tape symbol. -/
theorem cell_time (i : ℕ) (s : StaticInput.Symbol Γ) (d : ResetProtocol.Symbol Γ Λ)
    (hi : (row 0 i).2 = .cell s d) (t : Fin (C.cylinder.height + 1)) :
    ∃ d', (row t i).2 = .cell s d' := by
  refine Fin.induction ⟨d, hi⟩ (fun j ih => ?_) t
  obtain ⟨d', hd⟩ := ih
  obtain ⟨l, r, h⟩ := centered_evolution M input P E block H hH S hcover C j i
  have he := h.2
  rw [hd] at he
  obtain ⟨d'', hd'', _⟩ := he
  exact ⟨d'', hd''⟩

/-- Every initial Start in the actual cyclic row reads the exact input
word.  A right wall inside this word contradicts the concrete table. -/
theorem initial_prefix_read (offset : ℕ) (hs : LocalSystem.IsStart (row 0 offset).2)
    (j : ℕ) (hj : j < (CausalLocalSystem.inputSymbols input).length) :
    LocalSystem.staticPart (row 0 (offset + j)).2 = (CausalLocalSystem.inputSymbols input)[j]? := by
  have hRule : machinePrefixRule (Λ := Λ) input ∈ tableRules M input := by simp [tableRules]
  have h := prefix_legal term init mark P E block H hC S hcover C
    (CausalLocalSystem.inputSymbols input).length
    (liftedTable term (ClockedLocalSystem.prefixTable input))
    (StructuralWindowCompiler.window_free term init mark P E block (tableRules M input)
      H hH (machinePrefixRule input) hRule) 0 offset
  have ht := (mem_liftedTable term (ClockedLocalSystem.prefixTable input)
    (fun i : Fin ((CausalLocalSystem.inputSymbols input).length + 1) =>
      rawRow M input P E block H hH S hcover C 0 (offset + i.val))).mp h
  have hproj := (ClockedLocalSystem.mem_prefixTable input _).mp ht
  have hp := (CausalLocalSystem.mem_prefixTable input _).mp hproj
    (by simpa [actualRow] using initial_stage M input P E block H hH S hcover C offset)
    (by simpa [actualRow] using hs) ⟨j, hj⟩
  simpa only [actualRow, Fin.val_castSucc, List.get_eq_getElem, List.getElem?_eq_getElem hj] using hp

variable (offset n : ℕ)
  (hl : (actualRow M input P E block H hH S hcover C 0 offset).2 = .leftWall)
  (hr : (actualRow M input P E block H hH S hcover C 0 (offset + n + 1)).2 = .rightWall)
  (hc : ∀ i : Fin n, ∃ s d,
    (actualRow M input P E block H hH S hcover C 0 (offset + i.val + 1)).2 = .cell s d)

/-- Extract each wall frame from the same actual horizontal positions.
The initial wall interval is preserved by proved transition-table facts. -/
noncomputable def wallFrame (t : Fin (C.cylinder.height + 1)) : CausalLocalSystem.Frame M n where
  label := fun i => row t (offset + i.val)
  left_wall := by simpa using left_wall_time M input P E block H hH S hcover C offset hl t
  right_wall := by
    simpa only [Fin.val_last, Nat.add_assoc] using
      right_wall_time M input P E block H hH S hcover C (offset + n + 1) hr t
  interior := by
    intro i
    obtain ⟨s, d, hd⟩ := hc i
    obtain ⟨d', hd'⟩ := cell_time M input P E block H hH S hcover C
      (offset + i.val + 1) s d hd t
    exact ⟨s, d', by simpa only [LocalSystem.centerIndex, Nat.add_assoc] using hd'⟩
  horizontal := by
    intro i
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      row_horizontal M input P E block H hH S hcover C t (offset + i.val)

local notation "frames" => wallFrame M input P E block H hH S hcover C offset n hl hr hc

theorem wallFrame_evolution (t : Fin C.cylinder.height) (i : Fin n) :
    CausalLocalSystem.Evolution M ((frames t.castSucc).label (LocalSystem.leftIndex i))
      ((frames t.castSucc).label (LocalSystem.centerIndex i))
      ((frames t.castSucc).label (LocalSystem.rightIndex i))
      ((frames t.succ).label (LocalSystem.centerIndex i)) := by
  simpa only [wallFrame, LocalSystem.leftIndex, LocalSystem.centerIndex,
    LocalSystem.rightIndex, Nat.add_assoc] using
    row_evolution M input P E block H hH S hcover C t (offset + i.val)

theorem wallFrame_input_valid :
    StaticInput.Valid input (List.ofFn (frames 0).toFrame.static) := by
  apply (frames 0).input_valid_of_forward input (fun i => row 0 (offset + i)) (fun _ => rfl)
  intro i hi j hj
  simpa only [Nat.add_assoc] using
    initial_prefix_read M input P E block H hH S hcover C (offset + i) hi j hj

include C hl hr hc in
/-- The original hypergraph's actual wall cylinder supplies a genuine
ordinary machine computation on the exact prescribed input. -/
theorem wall_cylinder_halts : (TM0.eval M input).Dom := by
  apply CausalLocalSystem.trace_halts_of_valid M input
    (height_pos M input P E block H hH S hcover C) frames
  · simpa only [CausalLocalSystem.Frame.phase, wallFrame, Fin.val_zero, Nat.add_zero] using
      initial_stage M input P E block H hH S hcover C offset
  · simpa only [CausalLocalSystem.Frame.phase, wallFrame, Fin.val_zero, Nat.add_zero] using
      terminal_stage M input P E block H hH S hcover C offset
  · exact wallFrame_evolution M input P E block H hH S hcover C offset n hl hr hc
  · exact wallFrame_input_valid M input P E block H hH S hcover C offset n hl hr hc

omit offset n hl hr hc in
/-- The seed forces its own actual wall segment.  No well-formed-frame
premise and no semantic machine-correctness premise are supplied. -/
theorem seeded_cylinder_halts (hseed : CausalLocalSystem.seed (row 0 0) = true) : (TM0.eval M input).Dom := by
  obtain ⟨offset, n, _, hl, hr, hc⟩ := CausalLocalSystem.wall_interval_of_seed M (row 0)
    C.cylinder.width C.cylinder.width_pos
    (row_periodic M input P E block H hH S hcover C 0)
    (row_horizontal M input P E block H hH S hcover C 0) hseed
  exact wall_cylinder_halts M input P E block H hH S hcover C offset n hl hr hc

omit offset n hl hr hc in
include C in
/-- The existing four-position phase witness supplies the seed.  Together
with the actual extracted cylinder this proves genuine machine halting. -/
theorem phase_cylinder_halts {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed E block H S p c b₀ b₁) :
    (TM0.eval M input).Dom := by
  obtain ⟨s, _, hs, hdecl⟩ := W.seed_declared
  apply seeded_cylinder_halts M input P E block H hH S hcover C
  have hrow := StructuralInputCylinder.rowState_declared term init mark P E block
    (tableRules M input) H hH S hcover C 0 0
  rw [(C.cylinder.row 0).start_eq, C.cylinder.first] at hrow
  have heq : rawRow M input P E block H hH S hcover C 0 0 = s :=
    Sum.inl.inj (Finset.singleton_inj.mp (hrow.symm.trans hdecl))
  change CausalLocalSystem.seed (ClockedLocalSystem.project
    (rawRow M input P E block H hH S hcover C 0 0)) = true
  rw [heq]
  exact hs

end TuranUniversality.StructuralThree.StructuralClockedMachineSemantics
