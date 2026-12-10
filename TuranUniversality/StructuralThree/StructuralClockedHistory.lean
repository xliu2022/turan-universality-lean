module

public import TuranUniversality.StructuralThree.StructuralClockedMachineSemantics
public import TuranUniversality.Computation.ClockedPrimitiveHistory

/-!
# The actual extracted cylinder is a full clocked cyclic history

Every state is the singleton declaration of its original graph vertex.
Avoidance of the three literal finite tables supplies the horizontal,
radius-one, and input checks of `CyclicHistory`.  Consequently every wall
interval has the proved canonical machine history, including both wall
updates.  Horizontal covering multiplicity is handled separately.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedHistory

open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralLegalCylinder StructuralMachineWindows
  CausalWindowGrammar StructuralClockedMachineSemantics

universe u v w z
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "ProductState" => ClockedLocalSystem.State Γ Λ
local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed P E block H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input) H hH)
    S hcover x p c b)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E block (tableRules M input) H hH
local notation "raw" => rawRow M input P E block H hH S hcover C

theorem raw_horizontal (t : Fin (C.cylinder.height + 1)) (offset : ℕ) :
    ClockedLocalSystem.Horizontal M (raw t offset) (raw t (offset + 1)) := by
  have hRule : horizontalRule M ∈ tableRules M input := by simp [tableRules]
  have h := prefix_legal term init mark P E block H hC S hcover C 1
    (liftedTable term (ClockedLocalSystem.horizontalTable M))
    (StructuralWindowCompiler.window_free term init mark P E block (tableRules M input)
      H hH (horizontalRule M) hRule) t offset
  have ht := (mem_liftedTable term (ClockedLocalSystem.horizontalTable M)
    (fun i : Fin 2 => raw t (offset + i.val))).mp h
  simpa using (ClockedLocalSystem.mem_horizontalTable M _).mp ht

theorem raw_evolution (t : Fin C.cylinder.height) (offset : ℕ) :
    ClockedLocalSystem.Evolution M (raw t.castSucc offset)
      (raw t.castSucc (offset + 1)) (raw t.castSucc (offset + 2))
      (raw t.succ (offset + 1)) := by
  have hRule : machineTransitionRule M ∈ tableRules M input := by simp [tableRules]
  have h := StructuralInputCylinder.transition_trace term init mark P E block
    (tableRules M input) H hH S hcover C (ClockedLocalSystem.transitionTable M) hRule t offset
  simpa [rawRow] using (ClockedLocalSystem.mem_transitionTable M _).mp h

/-- No simulation or frame assumption is supplied: this is the actual
full product row read from the original graph. -/
noncomputable def history : ClockedLocalSystem.CyclicHistory M input C.cylinder.width C.cylinder.height where
  width_pos := C.cylinder.width_pos
  row := raw
  periodic := StructuralInputCylinder.rowState_periodic term init mark P E block (tableRules M input)
    H hH S hcover C
  horizontal := raw_horizontal M input P E block H hH S hcover C
  evolution := raw_evolution M input P E block H hH S hcover C
  initial := fun i => by
    simpa only [rawRow, ClockedLocalSystem.initial, beq_iff_eq] using
      StructuralInputCylinder.initial_rowState term init mark P E block (tableRules M input)
        H hH S hcover C i
  terminal := fun i => by
    simpa only [rawRow, ClockedLocalSystem.terminal, beq_iff_eq] using
      StructuralInputCylinder.terminal_rowState term init mark P E block (tableRules M input)
        H hH S hcover C i
  prefix_check := initial_prefix_read M input P E block H hH S hcover C

theorem history_seed_of_phase {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness term init mark E block H S p c b₀ b₁) :
    mark ((history M input P E block H hH S hcover C).row 0 0) = true := by
  obtain ⟨s, _, hs, hdecl⟩ := W.seed_declared
  have hrow := StructuralInputCylinder.rowState_declared term init mark P E block
    (tableRules M input) H hH S hcover C 0 0
  rw [(C.cylinder.row 0).start_eq, C.cylinder.first] at hrow
  have heq : raw 0 0 = s := Sum.inl.inj (Finset.singleton_inj.mp (hrow.symm.trans hdecl))
  change mark (raw 0 0) = true
  rw [heq]
  exact hs

end TuranUniversality.StructuralThree.StructuralClockedHistory
