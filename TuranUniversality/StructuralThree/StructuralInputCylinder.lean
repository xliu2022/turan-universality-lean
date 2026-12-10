module

public import TuranUniversality.StructuralThree.StructuralLegalCylinder
public import TuranUniversality.StructuralThree.StructuralMachineWindows

@[expose] public section

/-! # Actual cylinder rows, supplied state transitions and the input prefix

The extracted cylinder carries actual singleton-declared states. Its
initial row reads the compiled binary input, delimiter and padding after
any declared left wall. A short horizontal period is impossible because
it would place another left wall inside that prescribed word. Supplied
radius-one state tables govern every pair of successive complete rows.
-/

namespace TuranUniversality.StructuralThree.StructuralInputCylinder

open StructuralPhysicalTypes RootedGraphSplit StructuralCausalCylinder
  StructuralLegalCylinder StructuralMachineWindows CausalWindowGrammar

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate terminal initial seed P E block H
    (StructuralWindowCompiler.causal_avoidance terminal initial seed P E block rules H hH)
    S hcover x p c b)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  terminal initial seed P E block rules H hH

/-- The state of a cyclic row at any natural-number position. -/
noncomputable def rowState (t : Fin (C.cylinder.height+1)) (i : ℕ) : State :=
  state terminal initial seed P E block H hC S hcover C
    (coordinate terminal initial seed P E block H hC S hcover C t i)

theorem rowState_periodic (t : Fin (C.cylinder.height+1)) (i : ℕ) :
    rowState terminal initial seed P E block rules H hH S hcover C t (i+C.cylinder.width) =
      rowState terminal initial seed P E block rules H hH S hcover C t i := by
  simp only [rowState, coordinate, Nat.add_mod_right]

theorem rowState_declared (t : Fin (C.cylinder.height+1)) (i : ℕ) :
    GuardedRootCode.candidates E (outer H) ((C.cylinder.row t).vertex i) =
      {master terminal (rowState terminal initial seed P E block rules H hH S hcover C t i)} := by
  have hs := state_declared terminal initial seed P E block H hC S hcover C
    (coordinate terminal initial seed P E block H hC S hcover C t i)
  change GuardedRootCode.candidates E (outer H)
    ((C.cylinder.row t).vertex (i % C.cylinder.width)) =
      {master terminal (rowState terminal initial seed P E block rules H hH S hcover C t i)} at hs
  rw [row_vertex_mod] at hs
  exact hs

theorem initial_rowState (i : ℕ) :
    initial (rowState terminal initial seed P E block rules H hH S hcover C 0 i) = true := by
  obtain ⟨s,hs,hdecl⟩ := C.initial_row i
  have heq := Finset.singleton_inj.mp
    ((rowState_declared terminal initial seed P E block rules H hH S hcover C 0 i).symm.trans hdecl)
  have hstate := Sum.inl.inj heq
  simpa only [hstate] using hs

theorem terminal_rowState (i : ℕ) :
    terminal (rowState terminal initial seed P E block rules H hH S hcover C
      (Fin.last C.cylinder.height) i) = true := by
  obtain ⟨s,hs,hdecl⟩ := C.terminal_row i
  have heq := Finset.singleton_inj.mp
    ((rowState_declared terminal initial seed P E block rules H hH S hcover C
      (Fin.last C.cylinder.height) i).symm.trans hdecl)
  have hstate := Sum.inl.inj heq
  simpa only [hstate] using hs

/-- The compiled initial-prefix table holds on the actual complete
initial row, including every cyclic choice of its starting coordinate. -/
theorem initial_prefix_valid (readSymbol : State → InputSymbol) (β : List Bool)
    (hRule : prefixRule terminal initial readSymbol β ∈ rules) (offset : ℕ) :
    (fun i : Fin ((inputWord β).length+1) =>
      rowState terminal initial seed P E block rules H hH S hcover C 0 (offset+i.val)) ∈
        prefixAllowed initial readSymbol β := by
  apply (mem_liftedTable terminal (prefixAllowed initial readSymbol β) _).mp
  exact prefix_legal terminal initial seed P E block H hC S hcover C (inputWord β).length
    (liftedTable terminal (prefixAllowed initial readSymbol β))
    (StructuralWindowCompiler.window_free terminal initial seed P E block rules H hH
      (prefixRule terminal initial readSymbol β) hRule) 0 offset

/-- From an actual initial left wall the next cells read beta, then the
delimiter and padding, in the original hypergraph's declared states. -/
theorem initial_input_read (readSymbol : State → InputSymbol) (β : List Bool)
    (hRule : prefixRule terminal initial readSymbol β ∈ rules) (offset : ℕ)
    (hWall : readSymbol
      (rowState terminal initial seed P E block rules H hH S hcover C 0 offset) = InputSymbol.leftWall)
    (i : Fin (inputWord β).length) :
    readSymbol (rowState terminal initial seed P E block rules H hH S hcover C
      0 (offset+i.val+1)) = (inputWord β).get i := by
  have hv := initial_prefix_valid terminal initial seed P E block rules H hH S hcover C
    readSymbol β hRule offset
  have hi : initial (rowState terminal initial seed P E block rules H hH S hcover C
      0 (offset+(0:Fin ((inputWord β).length+1)).val)) = true := by
    simpa using initial_rowState terminal initial seed P E block rules H hH S hcover C offset
  have hw : readSymbol (rowState terminal initial seed P E block rules H hH S hcover C
      0 (offset+(0:Fin ((inputWord β).length+1)).val)) = InputSymbol.leftWall := by simpa using hWall
  simpa only [Fin.val_succ, Nat.add_assoc] using
    (mem_prefixAllowed initial readSymbol β _).mp hv hi hw i

/-- The actual row must be longer than beta, delimiter and padding.
This handles every short-cycle identification without an injectivity
assumption on the logical prefix positions. -/
theorem width_gt_inputWord (readSymbol : State → InputSymbol) (β : List Bool)
    (hRule : prefixRule terminal initial readSymbol β ∈ rules) (offset : ℕ)
    (hWall : readSymbol
      (rowState terminal initial seed P E block rules H hH S hcover C 0 offset) = InputSymbol.leftWall) :
    (inputWord β).length < C.cylinder.width := by
  by_contra hnot
  have hwle : C.cylinder.width ≤ (inputWord β).length := Nat.le_of_not_gt hnot
  have hwpos := C.cylinder.width_pos
  let i : Fin (inputWord β).length := ⟨C.cylinder.width-1, by omega⟩
  have hread := initial_input_read terminal initial seed P E block rules H hH S hcover C
    readSymbol β hRule offset hWall i
  have hi : offset+i.val+1 = offset+C.cylinder.width := by dsimp [i]; omega
  rw [hi, rowState_periodic, hWall] at hread
  have hmem := List.get_mem (inputWord β) i
  rw [← hread] at hmem
  exact inputWord_no_leftWall β hmem

/-- Every successive pair of actual row words satisfies the supplied
radius-one transition table at every cyclic position. -/
theorem transition_trace (allowed : Finset (Fin 4 → State))
    (hRule : transitionRule terminal allowed ∈ rules)
    (t : Fin C.cylinder.height) (offset : ℕ) :
    ![rowState terminal initial seed P E block rules H hH S hcover C t.castSucc offset,
      rowState terminal initial seed P E block rules H hH S hcover C t.castSucc (offset+1),
      rowState terminal initial seed P E block rules H hH S hcover C t.castSucc (offset+2),
      rowState terminal initial seed P E block rules H hH S hcover C t.succ (offset+1)] ∈ allowed := by
  apply (mem_liftedTable terminal allowed _).mp
  have ht := radiusOne_legal terminal initial seed P E block H hC S hcover C
    (liftedTable terminal allowed)
    (StructuralWindowCompiler.window_free terminal initial seed P E block rules H hH
      (transitionRule terminal allowed) hRule) t offset
  convert ht using 1
  funext i
  fin_cases i <;> rfl

end TuranUniversality.StructuralThree.StructuralInputCylinder
