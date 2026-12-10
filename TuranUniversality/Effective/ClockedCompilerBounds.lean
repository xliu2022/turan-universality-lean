module

public import TuranUniversality.StructuralThree.ClockedFramePinning
public import TuranUniversality.Effective.LocalTables

@[expose] public section

/-! # Primitive-recursive bounds for the actual clocked rooted compiler

All fixed physical and causal rules have at most eleven positions and
twenty-four atoms.  The actual input-prefix window contributes linearly in
the encoded tape length.  Strict separation and complete rooted compilation
then give an explicit bound on every forbidden rooted graph, including its
auxiliary witnesses.  This is a bound on the existing semantic family, not
on a replacement family supplied as an assumption.
-/

namespace TuranUniversality.StructuralThree.StructuralWindowCompiler

open DecodedGuardedPatterns StructuralPhysicalTypes CausalWindowGrammar

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial : State → Bool)

theorem tableFamily_count_le (rules : List (Rule (Kind State terminal))) (N : ℕ)
    (hN : ∀ R ∈ rules, count R.nodes R.horizontal R.vertical ≤ N)
    (Q : Pattern (Kind State terminal) Block) (hQ : Q ∈ tableFamily terminal initial rules) :
    Q.count ≤ N := by
  induction rules with
  | nil => simp [tableFamily] at hQ
  | cons R rules ih =>
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact (family_count_le (schema terminal initial) R.shape R.allowed Q hQ).trans
        (hN R (List.mem_cons_self))
    · exact ih (fun T hT => hN T (List.mem_cons_of_mem R hT)) hQ

theorem tableFamily_atoms_le (rules : List (Rule (Kind State terminal))) (M : ℕ)
    (hM : ∀ R ∈ rules, count R.nodes R.horizontal R.vertical +
      2*R.horizontal + 4*R.vertical ≤ M)
    (Q : Pattern (Kind State terminal) Block) (hQ : Q ∈ tableFamily terminal initial rules) :
    Q.atoms.card ≤ M := by
  induction rules with
  | nil => simp [tableFamily] at hQ
  | cons R rules ih =>
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact (family_atoms_le (schema terminal initial) R.shape R.allowed Q hQ).trans
        (hM R (List.mem_cons_self))
    · exact ih (fun T hT => hM T (List.mem_cons_of_mem R hT)) hQ

end TuranUniversality.StructuralThree.StructuralWindowCompiler

namespace TuranUniversality.Effective.ClockedCompilerBounds

open StructuralThree StructuralPhysicalTypes DecodedGuardedPatterns
  StructuralWindowCompiler CausalWindowGrammar StructuralClockedMachineSemantics
  TuranUniversality.Computation Turing

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def slotBound (l : ℕ) : ℕ := 11 + 2*l
def atomBound (l : ℕ) : ℕ := 24 + 4*l

/-- `q` counts the fixed roots, `n` the inner forbidden graph's vertices,
and `l` the literal tape input.  The square is the cost of making every
strict inequality explicit before compatible identifications are compiled. -/
def rootedBound (q n l : ℕ) : ℕ :=
  q + max n (max 6 (slotBound l + 2*(atomBound l + (slotBound l)^2)))

universe u v w
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

omit [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ] in
theorem inputSymbols_length (input : List Γ) :
    (CausalLocalSystem.inputSymbols input).length = input.length + 1 := by
  cases input <;> simp [CausalLocalSystem.inputSymbols, StaticInput.inputWord]

theorem rule_count_le (M : TM0.Machine Γ Λ) (input : List Γ)
    (R : Rule (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal))
    (hR : R ∈ tableRules M input) :
    count R.nodes R.horizontal R.vertical ≤ slotBound input.length := by
  simp only [tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl <;>
    simp [horizontalRule, machineTransitionRule, machinePrefixRule,
      StructuralMachineWindows.stateRule, StructuralMachineWindows.transitionRule,
      count, prefixWindow, radiusOne, slotBound, inputSymbols_length] <;> omega

theorem rule_atoms_le (M : TM0.Machine Γ Λ) (input : List Γ)
    (R : Rule (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal))
    (hR : R ∈ tableRules M input) :
    count R.nodes R.horizontal R.vertical + 2*R.horizontal + 4*R.vertical ≤
      atomBound input.length := by
  simp only [tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl <;>
    simp [horizontalRule, machineTransitionRule, machinePrefixRule,
      StructuralMachineWindows.stateRule, StructuralMachineWindows.transitionRule,
      count, prefixWindow, radiusOne, atomBound, inputSymbols_length] <;> omega

theorem family_count_le (M : TM0.Machine Γ Λ) (input : List Γ)
    (Q : Pattern (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) Block)
    (hQ : Q ∈ StructuralWindowCompiler.family ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed (tableRules M input)) :
    Q.count ≤ slotBound input.length := by
  rcases Finset.mem_union.mp hQ with hQ | hQ
  · exact (StructuralCausalRules.count_le _ _ _ Q hQ).trans (by unfold slotBound; omega)
  · exact tableFamily_count_le _ _ _ _ (rule_count_le M input) Q hQ

theorem family_atoms_le (M : TM0.Machine Γ Λ) (input : List Γ)
    (Q : Pattern (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) Block)
    (hQ : Q ∈ StructuralWindowCompiler.family ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed (tableRules M input)) :
    Q.atoms.card ≤ atomBound input.length := by
  rcases Finset.mem_union.mp hQ with hQ | hQ
  · exact (StructuralCausalRules.atoms_le _ _ _ Q hQ).trans (by unfold atomBound; omega)
  · exact tableFamily_atoms_le _ _ _ _ (rule_atoms_le M input) Q hQ

variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]

theorem table_rooted_order_le (M : TM0.Machine Γ Λ) (input : List Γ)
    {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
    (block : Roots → Block) (A : RootedGraphPatterns.Packed Roots)
    (hA : A ∈ StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) :
    RootedGraphPatterns.order A ≤ rootedBound (Fintype.card Roots) n input.length :=
  RootedStrictComplete.rootedFamily_order_le P E (payload ClockedLocalSystem.terminal) block
    (StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
      ClockedLocalSystem.seed (tableRules M input)) (slotBound input.length) (atomBound input.length)
    (family_count_le M input) (family_atoms_le M input) A hA

end TuranUniversality.Effective.ClockedCompilerBounds

namespace TuranUniversality.Effective.ClockedCompilerBounds

open StructuralThree ClockedFixedParameters TuranUniversality.Computation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- Only the inner compiler's vertex count and the encoded input length
vary with the original binary word. -/
noncomputable def bound (p : Parameters) (β : BinaryWord) : ℕ :=
  rootedBound (Fintype.card p.Roots) (forbiddenCompiler β).1 (Interpreter.input β).length

theorem bound_primrec (p : Parameters) : Primrec (bound p) := by
  have hl : Primrec (fun β : BinaryWord => (Interpreter.input β).length) :=
    Primrec.list_length.comp interpreterInput_primrec
  have hN : Primrec (fun β : BinaryWord => slotBound (Interpreter.input β).length) :=
    Primrec.nat_add.comp (Primrec.const 11) (Primrec.nat_mul.comp (Primrec.const 2) hl)
  have hM : Primrec (fun β : BinaryWord => atomBound (Interpreter.input β).length) :=
    Primrec.nat_add.comp (Primrec.const 24) (Primrec.nat_mul.comp (Primrec.const 4) hl)
  exact (Primrec.nat_add.comp (Primrec.const (Fintype.card p.Roots))
    (Primrec.nat_max.comp (Primrec.fst.comp forbiddenCompiler_primrec)
      (Primrec.nat_max.comp (Primrec.const 6)
        (Primrec.nat_add.comp hN (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp hM (Primrec.nat_mul.comp hN hN))))))).of_eq
    (fun β => by simp only [bound, rootedBound, pow_two])

set_option maxRecDepth 65536 in
theorem rooted_order_le (p : Parameters) (β : BinaryWord)
    (A : RootedGraphPatterns.Packed p.Roots) (hA : A ∈ p.rootedFamily β) :
    RootedGraphPatterns.order A ≤ bound p β :=
  table_rooted_order_le (Γ := TapeAlphabet) (Λ := StatePadding.MachineState p.padding)
    (Roots := p.Roots) (StatePadding.universalMachine p.padding) (Interpreter.input β)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock A hA

set_option maxRecDepth 65536 in
theorem rooted_data_le (p : Parameters) (β : BinaryWord)
    (A : RootedGraphPatterns.Packed p.Roots) (hA : A ∈ p.rootedFamily β) : A.1 ≤ bound p β := by
  have h := rooted_order_le p β A hA
  unfold RootedGraphPatterns.order at h
  omega

end TuranUniversality.Effective.ClockedCompilerBounds
