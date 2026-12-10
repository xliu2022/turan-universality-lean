module

public import TuranUniversality.StructuralThree.StructuralClockedMachineSemantics

@[expose] public section

/-! # Exact fixed-grammar and dynamic-prefix separation

The original rooted compiler is equivalent to its input-independent
horizontal/evolution compiler together with the literal prefix-window law
on the same actual outer graph.  This permits a primitive-recursive numeric
checker to retain the fixed catalogue and compute only the varying prefix.
-/

namespace TuranUniversality.Effective.ClockedCompilerSemantics

open StructuralThree StructuralPhysicalTypes StructuralWindowCompiler
  StructuralClockedMachineSemantics CausalWindowGrammar CausalWindowSemantics
  TuranUniversality.Computation Turing RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

noncomputable def baseRules (M : TM0.Machine Γ Λ) :
    List (Rule (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)) :=
  [horizontalRule M, machineTransitionRule M]

theorem family_split (M : TM0.Machine Γ Λ) (input : List Γ) :
    StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
      ClockedLocalSystem.seed (tableRules M input) =
    StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
      ClockedLocalSystem.seed (baseRules M) ∪
      CausalWindowGrammar.family (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
        (prefixWindow (CausalLocalSystem.inputSymbols input).length)
        (StructuralMachineWindows.liftedTable ClockedLocalSystem.terminal
          (ClockedLocalSystem.prefixTable (Λ := Λ) input)) := by
  ext Q
  simp only [StructuralWindowCompiler.family, tableFamily, tableRules, baseRules,
    List.foldr_cons, List.foldr_nil, Finset.union_empty, Finset.mem_union,
    machinePrefixRule, StructuralMachineWindows.stateRule]
  tauto

variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]

noncomputable def baseRootedFamily (M : TM0.Machine Γ Λ) {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
    (block : Roots → Block) : Finset (RootedGraphPatterns.Packed Roots) :=
  StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial
    ClockedLocalSystem.seed P E block (baseRules M)

variable {Data : Type z} [DecidableEq Data]

theorem free_iff (M : TM0.Machine Γ Λ) (input : List Γ)
    {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
    (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial
        ClockedLocalSystem.seed P E block (tableRules M input)) H ↔
      RootedGraphPatterns.Free (baseRootedFamily M P E block) H ∧
      TableLaw E block (outer H) (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
        (prefixWindow (CausalLocalSystem.inputSymbols input).length)
        (StructuralMachineWindows.liftedTable ClockedLocalSystem.terminal
          (ClockedLocalSystem.prefixTable (Λ := Λ) input)) := by
  rw [StructuralWindowCompiler.model_iff, baseRootedFamily, StructuralWindowCompiler.model_iff]
  have hr := DecodedPatternFamilies.free_union E block (outer H) (inner H)
    (StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
      ClockedLocalSystem.seed (baseRules M))
    (CausalWindowGrammar.family (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
      (prefixWindow (CausalLocalSystem.inputSymbols input).length)
      (StructuralMachineWindows.liftedTable ClockedLocalSystem.terminal
        (ClockedLocalSystem.prefixTable (Λ := Λ) input)))
  rw [CausalWindowSemantics.free_family_iff] at hr
  constructor
  · intro h
    have hh := h.rules
    rw [family_split] at hh
    obtain ⟨hb,hp⟩ := hr.mp hh
    exact ⟨⟨h.endpoint,hb,h.code_legal⟩,hp⟩
  · rintro ⟨h,hp⟩
    refine ⟨h.endpoint,?_,h.code_legal⟩
    rw [family_split]
    exact hr.mpr ⟨h.rules,hp⟩

end TuranUniversality.Effective.ClockedCompilerSemantics
