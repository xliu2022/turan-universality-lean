module

public import TuranUniversality.StructuralThree.StructuralWindowCompiler

@[expose] public section

/-! # Supplied transition tables and binary-input prefix restrictions

Finite state tables are lifted to actual master-type tables. The radius-one
shape reads three old cells and the next center. A binary input produces
the explicit initial prefix beta, delimiter, padding following each initial
left wall. Every rule is a finite computation and detects overlapping short
rows through the general compatible-identification compiler.

The transition table, state alphabet and read-only projection remain supplied
data. Their equivalence to the paper's universal machine, firing-squad stage,
and halting predicate is not a conclusion of this module.
-/

namespace TuranUniversality.StructuralThree.StructuralMachineWindows

open DecodedGuardedPatterns StructuralPhysicalTypes RootedGraphSplit
  ComputationalArrows CausalWindowGrammar CausalWindowSemantics StructuralWindowCompiler

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def liftedTable {k : ℕ} (allowed : Finset (Fin k → State)) :
    Finset (Fin k → Kind State terminal) :=
  allowed.image (fun labels i => master terminal (labels i))

omit [Fintype State] in
@[simp] theorem mem_liftedTable {k : ℕ} (allowed : Finset (Fin k → State))
    (labels : Fin k → State) :
    (fun i => master terminal (labels i)) ∈ liftedTable terminal allowed ↔ labels ∈ allowed := by
  constructor
  · intro h
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp h
    have hll : l = labels := by
      funext i
      exact Sum.inl.inj (congrFun heq i)
    simpa only [hll] using hl
  · intro h
    exact Finset.mem_image.mpr ⟨labels, h, rfl⟩

def stateRule {n h v : ℕ} (W : Window n h v) (allowed : Finset (Fin n → State)) :
    Rule (Kind State terminal) where
  nodes := n
  horizontal := h
  vertical := v
  shape := W
  allowed := liftedTable terminal allowed

/-- The four state records read by an actual radius-one update. -/
def transitionRule (allowed : Finset (Fin 4 → State)) : Rule (Kind State terminal) :=
  stateRule terminal radiusOne allowed

inductive InputSymbol where
  | bit : Bool → InputSymbol
  | delimiter
  | padding
  | leftWall
  | rightWall
  deriving DecidableEq

def inputWord (β : List Bool) : List InputSymbol :=
  β.map InputSymbol.bit ++ [InputSymbol.delimiter, InputSymbol.padding]

theorem inputWord_length (β : List Bool) : (inputWord β).length = β.length + 2 := by
  simp [inputWord]

theorem inputWord_no_rightWall (β : List Bool) : InputSymbol.rightWall ∉ inputWord β := by
  simp [inputWord]

theorem inputWord_no_leftWall (β : List Bool) : InputSymbol.leftWall ∉ inputWord β := by
  simp [inputWord]

/-- The condition is imposed only at an actual initial left wall. -/
def wordPrefixAllowed (readSymbol : State → InputSymbol) (word : List InputSymbol) :
    Finset (Fin (word.length+1) → State) :=
  Finset.univ.filter fun labels =>
    initial (labels 0) = true → readSymbol (labels 0) = InputSymbol.leftWall →
      ∀ i : Fin word.length, readSymbol (labels i.succ) = word.get i

def prefixAllowed (readSymbol : State → InputSymbol) (β : List Bool) :
    Finset (Fin ((inputWord β).length+1) → State) :=
  wordPrefixAllowed initial readSymbol (inputWord β)

omit [DecidableEq State] in
@[simp] theorem mem_wordPrefixAllowed (readSymbol : State → InputSymbol) (word : List InputSymbol)
    (labels : Fin (word.length+1) → State) :
    labels ∈ wordPrefixAllowed initial readSymbol word ↔
      (initial (labels 0) = true → readSymbol (labels 0) = InputSymbol.leftWall →
        ∀ i : Fin word.length, readSymbol (labels i.succ) = word.get i) := by
  simp [wordPrefixAllowed]

omit [DecidableEq State] in
@[simp] theorem mem_prefixAllowed (readSymbol : State → InputSymbol) (β : List Bool)
    (labels : Fin ((inputWord β).length+1) → State) :
    labels ∈ prefixAllowed initial readSymbol β ↔
      (initial (labels 0) = true → readSymbol (labels 0) = InputSymbol.leftWall →
        ∀ i : Fin (inputWord β).length, readSymbol (labels i.succ) = (inputWord β).get i) := by
  simp [prefixAllowed]

def wordPrefixRule (readSymbol : State → InputSymbol) (word : List InputSymbol) :
    Rule (Kind State terminal) :=
  stateRule terminal (prefixWindow word.length) (wordPrefixAllowed initial readSymbol word)

def prefixRule (readSymbol : State → InputSymbol) (β : List Bool) :
    Rule (Kind State terminal) :=
  wordPrefixRule terminal initial readSymbol (inputWord β)

/-- All truncation lengths are checked, so a wrong short present prefix
is forbidden even when the longer prefix has missing incidences. -/
def prefixRestrictions (readSymbol : State → InputSymbol) (β : List Bool) :
    List (Rule (Kind State terminal)) :=
  (List.range ((inputWord β).length+1)).map fun k =>
    wordPrefixRule terminal initial readSymbol ((inputWord β).take k)

theorem truncated_prefixRule_mem (readSymbol : State → InputSymbol) (β : List Bool)
    (k : ℕ) (hk : k ≤ (inputWord β).length) :
    wordPrefixRule terminal initial readSymbol ((inputWord β).take k) ∈
      prefixRestrictions terminal initial readSymbol β := by
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

theorem full_prefixRule_mem (readSymbol : State → InputSymbol) (β : List Bool) :
    prefixRule terminal initial readSymbol β ∈ prefixRestrictions terminal initial readSymbol β := by
  simpa only [List.take_length, prefixRule] using
    truncated_prefixRule_mem terminal initial readSymbol β (inputWord β).length le_rfl

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]

/-- Read an arbitrary supplied state table from a complete actual window. -/
theorem state_window_legal {q n h v : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)
    (W : Window n h v) (allowed : Finset (Fin n → State))
    (hRule : stateRule terminal W allowed ∈ rules)
    (A : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) A)
    (c : Fin n → Data) (labels : Fin n → State) (hcA : ∀ i, c i ∈ A)
    (hc : ∀ i, GuardedRootCode.candidates E (outer H) (c i) = {master terminal (labels i)})
    (hHoriz : ∀ i, Horizontal E block (outer H) (schema terminal initial) A
      (c (W.hSource i)) (c (W.hTarget i)))
    (hVert : ∀ i, Vertical E block (outer H) (schema terminal initial) A
      (c (W.vSource i)) (c (W.vTarget i))) : labels ∈ allowed := by
  apply (mem_liftedTable terminal allowed labels).mp
  exact actual_window_legal E block (outer H) (inner H) (schema terminal initial) W
    (liftedTable terminal allowed)
    (window_free terminal initial seed P E block rules H hH (stateRule terminal W allowed) hRule) A hcover c
    (fun i => master terminal (labels i)) hcA (fun i => master_mem terminal _) hc hHoriz hVert

/-- Every truncated or complete word rule reads its exact prescribed
symbols from a present horizontal path of the original graph. -/
theorem initial_word_prefix_read {q : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)
    (readSymbol : State → InputSymbol) (word : List InputSymbol)
    (hRule : wordPrefixRule terminal initial readSymbol word ∈ rules)
    (A : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) A)
    (c : Fin (word.length+1) → Data) (labels : Fin (word.length+1) → State)
    (hcA : ∀ i, c i ∈ A)
    (hc : ∀ i, GuardedRootCode.candidates E (outer H) (c i) = {master terminal (labels i)})
    (hHoriz : ∀ i : Fin word.length,
      Horizontal E block (outer H) (schema terminal initial) A (c i.castSucc) (c i.succ))
    (hInitial : initial (labels 0) = true) (hWall : readSymbol (labels 0) = InputSymbol.leftWall) :
    ∀ i : Fin word.length, readSymbol (labels i.succ) = word.get i := by
  have hvalid := state_window_legal terminal initial seed P E block rules H hH
    (prefixWindow word.length) (wordPrefixAllowed initial readSymbol word) hRule
    A hcover c labels hcA hc hHoriz (fun i => Fin.elim0 i)
  exact (mem_wordPrefixAllowed initial readSymbol word labels).mp hvalid hInitial hWall

/-- The explicitly generated binary-input rule forces beta, delimiter,
padding on every present initialized prefix of the original graph. -/
theorem initial_prefix_read {q : ℕ} (P : RGraph (Fin q) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)
    (readSymbol : State → InputSymbol) (β : List Bool)
    (hRule : prefixRule terminal initial readSymbol β ∈ rules)
    (A : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) A)
    (c : Fin ((inputWord β).length+1) → Data)
    (labels : Fin ((inputWord β).length+1) → State) (hcA : ∀ i, c i ∈ A)
    (hc : ∀ i, GuardedRootCode.candidates E (outer H) (c i) = {master terminal (labels i)})
    (hHoriz : ∀ i : Fin (inputWord β).length,
      Horizontal E block (outer H) (schema terminal initial) A (c i.castSucc) (c i.succ))
    (hInitial : initial (labels 0) = true) (hWall : readSymbol (labels 0) = InputSymbol.leftWall) :
    ∀ i : Fin (inputWord β).length, readSymbol (labels i.succ) = (inputWord β).get i := by
  have hvalid := state_window_legal terminal initial seed P E block rules H hH
    (prefixWindow (inputWord β).length) (prefixAllowed initial readSymbol β) hRule
    A hcover c labels hcA hc hHoriz (fun i => Fin.elim0 i)
  exact (mem_prefixAllowed initial readSymbol β labels).mp hvalid hInitial hWall

omit [DecidableEq State] in
/-- The prefix table also detects an early right wall, including on short
cyclic rows where logical prefix positions are identified. -/
theorem prefix_no_early_rightWall (readSymbol : State → InputSymbol) (β : List Bool)
    (labels : Fin ((inputWord β).length+1) → State)
    (hvalid : labels ∈ prefixAllowed initial readSymbol β)
    (hInitial : initial (labels 0) = true) (hWall : readSymbol (labels 0) = InputSymbol.leftWall)
    (i : Fin (inputWord β).length) : readSymbol (labels i.succ) ≠ InputSymbol.rightWall := by
  have hread := (mem_prefixAllowed initial readSymbol β labels).mp hvalid hInitial hWall i
  rw [hread]
  intro heq
  have hmem := List.get_mem (inputWord β) i
  rw [heq] at hmem
  exact inputWord_no_rightWall β hmem

end TuranUniversality.StructuralThree.StructuralMachineWindows
