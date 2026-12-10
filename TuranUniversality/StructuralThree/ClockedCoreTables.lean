module

public import TuranUniversality.StructuralThree.CylinderWindowLegality
public import TuranUniversality.StructuralThree.ClockedPhysicalCore
public import TuranUniversality.StructuralThree.StructuralClockedMachineSemantics

@[expose] public section

/-! # The constructed physical core obeys the actual interpreter tables

Each table is checked against the literal rotated frame history.  The
prefix condition is the actual input condition proved by trace completeness.
No table law or pattern avoidance is assumed by the final rule theorem.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedPhysicalCore

open Turing TuranUniversality.Computation
open CylinderPhysicalModel CylinderPhysicalTyping
open CausalWindowGrammar StructuralMachineWindows StructuralClockedMachineSemantics
open DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

universe u v w
variable {Γ : Type u} {Λ : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
variable (M : TM0.Machine Γ Λ) {n T : ℕ}
variable (rows : Fin (T + 1) → ClockedLocalSystem.Frame M n)
variable (h0 : (rows 0).phase = .initial)
variable (hlast : (rows (Fin.last T)).phase = .terminal)
variable (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))

local notation "L" => labeling M rows h0 hlast hstep

theorem horizontal_grid_law : Labeling.GridTableLaw L (horizontalRule M).shape (horizontalRule M).allowed := by
  change Labeling.GridTableLaw L (prefixWindow 1)
    (liftedTable ClockedLocalSystem.terminal (ClockedLocalSystem.horizontalTable M))
  intro c hh _
  apply (mem_liftedTable ClockedLocalSystem.terminal _ _).mpr
  apply (ClockedLocalSystem.mem_horizontalTable M _).mpr
  have hc : c 1 = next (c 0) := hh 0
  change ClockedLocalSystem.Horizontal M
    (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2)
    (ClockedLocalSystem.rotatedLabel rows (c 1).1 (c 1).2)
  rw [hc]
  simpa only [next, finRotate_apply] using ClockedLocalSystem.rotated_horizontal rows (c 0).1 (c 0).2

theorem transition_grid_law :
    Labeling.GridTableLaw L (machineTransitionRule M).shape (machineTransitionRule M).allowed := by
  change Labeling.GridTableLaw L radiusOne
    (liftedTable ClockedLocalSystem.terminal (ClockedLocalSystem.transitionTable M))
  intro c hh hv
  apply (mem_liftedTable ClockedLocalSystem.terminal _ _).mpr
  apply (ClockedLocalSystem.mem_transitionTable M _).mpr
  have h01 : c 1 = next (c 0) := hh 0
  have h12 : c 2 = next (c 1) := hh 1
  obtain ⟨e, he1, he3⟩ := hv 0
  change c 1 = before e at he1
  change c 3 = after e at he3
  have he0 : c 0 = (e.1.castSucc, (finRotate (n + 2)).symm e.2) := by
    apply next_injective
    rw [← h01, he1]
    simp only [next, before, ← finRotate_apply, Equiv.apply_symm_apply]
  change ClockedLocalSystem.Evolution M
    (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2)
    (ClockedLocalSystem.rotatedLabel rows (c 1).1 (c 1).2)
    (ClockedLocalSystem.rotatedLabel rows (c 2).1 (c 2).2)
    (ClockedLocalSystem.rotatedLabel rows (c 3).1 (c 3).2)
  rw [he0, h12, he1, he3]
  simpa only [before, after, next, finRotate_apply] using
    ClockedLocalSystem.rotated_evolution rows hstep e.1 e.2

omit [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] in
theorem prefix_coordinates {H W k : ℕ} [NeZero W] (c : Fin (k + 1) → Cell H W)
    (hc : ∀ i : Fin k, c i.succ = next (c i.castSucc)) (i : Fin (k + 1)) :
    c i = ((c 0).1, (finRotate W)^[i.val] (c 0).2) := by
  refine Fin.induction ?_ (fun j ih => ?_) i
  · simp
  · rw [hc j, ih]
    simp only [next, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply', finRotate_apply]

variable (input : List Γ)
variable (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
  ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
    LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
      (CausalLocalSystem.inputSymbols input)[j]?)

include hprefix

theorem prefix_grid_law :
    Labeling.GridTableLaw L (machinePrefixRule (Λ := Λ) input).shape (machinePrefixRule input).allowed := by
  change Labeling.GridTableLaw L (prefixWindow (CausalLocalSystem.inputSymbols input).length)
    (liftedTable ClockedLocalSystem.terminal (ClockedLocalSystem.prefixTable input))
  intro c hh _
  apply (mem_liftedTable ClockedLocalSystem.terminal _ _).mpr
  apply (ClockedLocalSystem.mem_prefixTable input _).mpr
  apply (CausalLocalSystem.mem_prefixTable input _).mpr
  intro hi hs j
  have hc (i : Fin ((CausalLocalSystem.inputSymbols input).length + 1)) :
      c i = ((c 0).1, (finRotate (n + 2))^[i.val] (c 0).2) :=
    prefix_coordinates c hh i
  have hp : (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2).phase = .initial := by
    change ClockedLocalSystem.coarse
      (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2).phase = .initial at hi
    cases he : (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2).phase <;>
      simp only [he, ClockedLocalSystem.coarse, reduceCtorEq] at hi ⊢
  have ht : (c 0).1 = 0 := by
    apply (ClockedLocalSystem.rotated_initial_iff rows h0 hstep (c 0).1 (c 0).2).mp
    simp only [ClockedLocalSystem.initial, hp, beq_self_eq_true]
  change LocalSystem.IsStart (ClockedLocalSystem.rotatedLabel rows (c 0).1 (c 0).2).label at hs
  rw [ht] at hs
  have hpref := ClockedLocalSystem.rotated_prefix rows input hprefix (c 0).2 hs j.val j.isLt
  change LocalSystem.staticPart
    (ClockedLocalSystem.rotatedLabel rows (c j.castSucc).1 (c j.castSucc).2).label = _
  rw [hc j.castSucc, ht]
  simpa only [Fin.val_castSucc, List.get_eq_getElem, List.getElem?_eq_getElem j.isLt] using hpref

theorem all_grid_laws (R : StructuralWindowCompiler.Rule
    (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal))
    (hR : R ∈ tableRules M input) : Labeling.GridTableLaw L R.shape R.allowed := by
  simp only [tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact horizontal_grid_law M rows h0 hlast hstep
  · exact transition_grid_law M rows h0 hlast hstep
  · exact prefix_grid_law M rows h0 hlast hstep input hprefix

variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots
  (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules
  ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed e)

/-- The complete actual local grammar is legal for the real constructed
core and every choice of the separate inner graph. -/
theorem rules_free (phase : Bool) (inner : RGraph (Vertex T (n + 2)) 3)
    (hq : 0 < Fintype.card Roots) (J : RGraph (Roots ⊕ Vertex T (n + 2)) 3) :
    Free (codePairs S.codes) S.rootBlock
      (StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
        ClockedLocalSystem.seed (tableRules M input))
      (SaturatedPresentation.graph (Labeling.presentation L S hmodules phase inner)) J :=
  Labeling.rules_free_of_grid L S hmodules phase inner hq J (tableRules M input)
    (all_grid_laws M rows h0 hlast hstep input hprefix)

end TuranUniversality.StructuralThree.ClockedPhysicalCore
