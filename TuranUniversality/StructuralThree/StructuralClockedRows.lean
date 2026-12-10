module

public import TuranUniversality.StructuralThree.StructuralClockedHistory
public import TuranUniversality.Computation.ClockedR1

/-!
# Literal machine rows on arbitrary actual horizontal components

No initial boundary, payload, or already accepting cylinder is required.
The actual singleton labels of any complete horizontal cycle obey the
concrete finite machine tables.  A full matching between two such rows
is a genuine `RowStep` of the clocked machine.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedRows

open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralClockedMachineSemantics StructuralMachineWindows CausalWindowGrammar
  FiniteHorizontalCycles

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]
  (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "seed" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E block
  (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E block H hC
local notation "HM" => typedHorizontal term init seed P E block H hL S hcover
local notation "VM" => typedVertical term init seed P E block H hL S hcover

/-- The chosen label is certified by the actual singleton candidate set. -/
noncomputable def cycleState {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (i : ℕ) : ClockedLocalSystem.State Γ Λ :=
  Classical.choose (declared_of_master_mem term E H S (C.mem i))

theorem cycleState_declared {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (i : ℕ) :
    GuardedRootCode.candidates E (outer H) (C.vertex i) =
      {master term (cycleState M input P E block H hH S hcover C i)} :=
  Classical.choose_spec (declared_of_master_mem term E H S (C.mem i))

theorem cycleState_eq {Reach Reach' : Data → Prop} {a b : Data}
    (C : Cycle HM Reach a) (D : Cycle HM Reach' b) (i j : ℕ)
    (h : C.vertex i = D.vertex j) :
    cycleState M input P E block H hH S hcover C i =
      cycleState M input P E block H hH S hcover D j := by
  have hc := cycleState_declared M input P E block H hH S hcover C i
  have hd := cycleState_declared M input P E block H hH S hcover D j
  rw [h] at hc
  exact Sum.inl.inj (Finset.singleton_inj.mp (hc.symm.trans hd))

theorem cycleState_periodic {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) :
    Function.Periodic (cycleState M input P E block H hH S hcover C) C.length := by
  intro i
  exact cycleState_eq M input P E block H hH S hcover C C _ _ (C.periodic i)

theorem cycle_prefix {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (k : ℕ)
    (allowed : Finset (Fin (k + 1) → ClockedLocalSystem.State Γ Λ))
    (hRule : stateRule term (prefixWindow k) allowed ∈ tableRules M input) (offset : ℕ) :
    (fun i : Fin (k + 1) => cycleState M input P E block H hH S hcover C
      (offset + i.val)) ∈ allowed := by
  apply (mem_liftedTable term allowed _).mp
  apply CausalWindowSemantics.actual_window_legal E block (outer H) (inner H)
    (schema term init) (prefixWindow k) (liftedTable term allowed)
    (StructuralWindowCompiler.window_free term init seed P E block (tableRules M input)
      H hH (stateRule term (prefixWindow k) allowed) hRule) S hcover
    (fun i => C.vertex (offset + i.val))
    (fun i => master term (cycleState M input P E block H hH S hcover C (offset + i.val)))
  · intro i
    exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters term) S (C.mem _)
  · intro i
    exact master_mem term _
  · intro i
    exact cycleState_declared M input P E block H hH S hcover C _
  · intro i
    apply (mem_typedHorizontal term init seed P E block H hL S hcover _ _).mp
    simpa only [prefixWindow, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc] using
      C.edge (offset + i.val)
  · exact fun i => Fin.elim0 i

theorem cycle_horizontal {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (i : ℕ) :
    ClockedLocalSystem.Horizontal M
      (cycleState M input P E block H hH S hcover C i)
      (cycleState M input P E block H hH S hcover C (i + 1)) := by
  have ht := cycle_prefix M input P E block H hH S hcover C 1
    (ClockedLocalSystem.horizontalTable M) (by simp [tableRules, horizontalRule]) i
  simpa using (ClockedLocalSystem.mem_horizontalTable M _).mp ht

theorem cycle_evolution {Reach Reach' : Data → Prop} {a b : Data}
    (C : Cycle HM Reach a) (D : Cycle HM Reach' b)
    (hV : ∀ i, (C.vertex i, D.vertex i) ∈ (VM).pairs) (offset : ℕ) :
    ClockedLocalSystem.Evolution M
      (cycleState M input P E block H hH S hcover C offset)
      (cycleState M input P E block H hH S hcover C (offset + 1))
      (cycleState M input P E block H hH S hcover C (offset + 2))
      (cycleState M input P E block H hH S hcover D (offset + 1)) := by
  let f : Fin 4 → Data := ![C.vertex offset, C.vertex (offset + 1),
    C.vertex (offset + 2), D.vertex (offset + 1)]
  let s : Fin 4 → ClockedLocalSystem.State Γ Λ :=
    ![cycleState M input P E block H hH S hcover C offset,
      cycleState M input P E block H hH S hcover C (offset + 1),
      cycleState M input P E block H hH S hcover C (offset + 2),
      cycleState M input P E block H hH S hcover D (offset + 1)]
  have ht : (fun i => master term (s i)) ∈ liftedTable term (ClockedLocalSystem.transitionTable M) := by
    apply CausalWindowSemantics.actual_window_legal E block (outer H) (inner H)
      (schema term init) radiusOne (liftedTable term (ClockedLocalSystem.transitionTable M))
      (StructuralWindowCompiler.window_free term init seed P E block (tableRules M input)
        H hH (machineTransitionRule M) (by simp [tableRules])) S hcover f _
    · intro i
      fin_cases i
      · exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters term) S (C.mem offset)
      · exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters term) S (C.mem (offset + 1))
      · exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters term) S (C.mem (offset + 2))
      · exact DecodedMatchingExtraction.vertices_subset E (outer H) (masters term) S (D.mem (offset + 1))
    · intro i
      exact master_mem term _
    · intro i
      fin_cases i
      · exact cycleState_declared M input P E block H hH S hcover C offset
      · exact cycleState_declared M input P E block H hH S hcover C (offset + 1)
      · exact cycleState_declared M input P E block H hH S hcover C (offset + 2)
      · exact cycleState_declared M input P E block H hH S hcover D (offset + 1)
    · intro i
      fin_cases i
      · exact (mem_typedHorizontal term init seed P E block H hL S hcover _ _).mp (C.edge offset)
      · change ComputationalArrows.Horizontal E block (outer H) (schema term init) S
          (C.vertex (offset + 1)) (C.vertex (offset + 2))
        simpa only [Nat.add_assoc] using
          (mem_typedHorizontal term init seed P E block H hL S hcover _ _).mp (C.edge (offset + 1))
    · intro i
      fin_cases i
      exact (mem_typedVertical term init seed P E block H hL S hcover _ _).mp (hV (offset + 1))
  exact (ClockedLocalSystem.mem_transitionTable M _).mp
    ((mem_liftedTable term (ClockedLocalSystem.transitionTable M) s).mp ht)

/-- A fixed-width finite row read from an actual complete component. -/
noncomputable def cycleRow {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (n : ℕ) : ClockedLocalSystem.CyclicRow n Γ Λ :=
  fun i => cycleState M input P E block H hH S hcover C i.val

theorem cycleRow_index {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (n : ℕ) (hlen : C.length = n + 1) (i : ℕ) :
    cycleRow M input P E block H hH S hcover C n (ClockedLocalSystem.cycleIndex n i) =
      cycleState M input P E block H hH S hcover C i := by
  have hp := cycleState_periodic M input P E block H hH S hcover C
  rw [hlen] at hp
  exact hp.map_mod_nat i

theorem cycleRow_legal {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (n : ℕ) (hlen : C.length = n + 1) :
    ClockedLocalSystem.RowLegal M (cycleRow M input P E block H hH S hcover C n) := by
  intro i
  have hr := ClockedLocalSystem.cycleIndex_succ n i.val
  rw [ClockedLocalSystem.cycleIndex_val] at hr
  rw [← hr, cycleRow_index M input P E block H hH S hcover C n hlen]
  exact cycle_horizontal M input P E block H hH S hcover C i.val

theorem cycleRow_step {Reach Reach' : Data → Prop} {a b : Data}
    (C : Cycle HM Reach a) (D : Cycle HM Reach' b) (n : ℕ)
    (hlenC : C.length = n + 1) (hlenD : D.length = n + 1)
    (hV : ∀ i, (C.vertex i, D.vertex i) ∈ (VM).pairs) :
    ClockedLocalSystem.RowStep M (cycleRow M input P E block H hH S hcover C n)
      (cycleRow M input P E block H hH S hcover D n) := by
  refine ⟨cycleRow_legal M input P E block H hH S hcover C n hlenC,
    cycleRow_legal M input P E block H hH S hcover D n hlenD, ?_⟩
  intro i
  let j := (finRotate (n + 1)).symm i
  have hj : ClockedLocalSystem.cycleIndex n (j.val + 1) = i := by
    rw [ClockedLocalSystem.cycleIndex_succ, ClockedLocalSystem.cycleIndex_val]
    exact (finRotate (n + 1)).apply_symm_apply i
  have hjj : ClockedLocalSystem.cycleIndex n (j.val + 2) = finRotate (n + 1) i := by
    rw [show j.val + 2 = (j.val + 1) + 1 by omega,
      ClockedLocalSystem.cycleIndex_succ, hj]
  have he := cycle_evolution M input P E block H hH S hcover C D hV j.val
  rw [← cycleRow_index M input P E block H hH S hcover C n hlenC (j.val + 1),
    ← cycleRow_index M input P E block H hH S hcover C n hlenC (j.val + 2),
    ← cycleRow_index M input P E block H hH S hcover D n hlenD (j.val + 1), hj, hjj] at he
  exact he

theorem cycleRow_flag {Reach : Data → Prop} {a : Data}
    (C : Cycle HM Reach a) (n : ℕ) (flag : ClockedLocalSystem.State Γ Λ → Bool) :
    flag (cycleRow M input P E block H hH S hcover C n 0) = masterFlag term E H flag a := by
  have h := cycleState_declared M input P E block H hH S hcover C 0
  rw [C.start_eq] at h
  exact (masterFlag_declared term E H flag h).symm

end TuranUniversality.StructuralThree.StructuralClockedRows
