module

public import TuranUniversality.Effective.FixedGrammarCompiler
public import TuranUniversality.Effective.RootedNumberedGraph
public import TuranUniversality.Effective.ClockedCompilerSemantics
public import TuranUniversality.Effective.ClockedLiftedPrefixCodes
public import TuranUniversality.Effective.PrefixDiagramSemantics

/-! # Primitive-recursive legality for the complete actual clocked grammar

The finite machine and root codes are fixed. Both the numeric inner graph
and the literal input word vary. The checker uses the exact existing fixed
rooted catalogue and the proved numeric implementation of the dynamic
prefix table. No primitive-recursion premise or semantic oracle is supplied.
-/

@[expose] public section

namespace TuranUniversality.Effective.ClockedRootedChecker

open StructuralThree StructuralPhysicalTypes RootedPatternCodes RootedGraphSplit
  TuranUniversality.Computation Turing

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {Roots Λ : Type} [Fintype Roots] [DecidableEq Roots]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] {q : ℕ}
  (e : Fin q ≃ Roots) (M : TM0.Machine TapeAlphabet Λ)
  (E : Kind (ClockedLocalSystem.State TapeAlphabet Λ) ClockedLocalSystem.terminal →
    Finset (Finset Roots)) (block : Roots → Block)

noncomputable def baseCodes : List Code :=
  fixedGrammarCodes e E (payload ClockedLocalSystem.terminal) block
    (StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
      ClockedLocalSystem.seed (ClockedCompilerSemantics.baseRules M))

noncomputable def Check (input : List TapeAlphabet) (P c : Code) : Prop :=
  RootedDirectChecker.Free q (completeCodes q P (baseCodes e M E block)) c ∧
    PrefixDiagramChecker.Law q (fun r => (e.symm r).val) E block
      (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
      (payload ClockedLocalSystem.terminal) (CausalLocalSystem.inputSymbols input).length
      (ClockedPrefixCodes.liftedWords ClockedLocalSystem.terminal input) c

noncomputable def legal (input : List TapeAlphabet) (P c : Code) : Bool :=
  @decide (Check e M E block input P c) (Classical.propDecidable _)

attribute [local irreducible] baseCodes

theorem check_primrec [Primcodable Roots] [Primcodable Block]
    {A : Type} [Primcodable A]
    {input : A → List TapeAlphabet} {P c : A → Code}
    (hi : Primrec input) (hP : Primrec P) (hc : Primrec c) :
    PrimrecPred (fun a => Check e M E block (input a) (P a) (c a)) := by
  have hcodes : Primrec (fun a => completeCodes q (P a) (baseCodes e M E block)) :=
    Primrec.list_cons.comp (inner_primrec.comp (Primrec.const q) hP)
      (Primrec.const (baseCodes e M E block))
  unfold Check
  apply PrimrecPred.and
  · exact RootedDirectChecker.free_primrec (Primrec.const q) hcodes hc
  · exact PrefixDiagramChecker.law_primrec q (fun r => (e.symm r).val) E block
      (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
      (payload ClockedLocalSystem.terminal)
      (Primrec.list_length.comp (ClockedPrefixCodes.inputSymbols_primrec.comp hi))
      ((ClockedPrefixCodes.liftedWords_primrec ClockedLocalSystem.terminal).comp hi) hc

theorem legal_primrec [Primcodable Roots] [Primcodable Block]
    {A : Type} [Primcodable A]
    {input : A → List TapeAlphabet} {P c : A → Code}
    (hi : Primrec input) (hP : Primrec P) (hc : Primrec c) :
    Primrec (fun a => legal e M E block (input a) (P a) (c a)) := by
  classical
  exact (check_primrec e M E block hi hP hc).decide

omit [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] in
theorem twoRoot_outer (c : Code) (r s : Roots) (a : Fin c.1) :
    Uniform.Edge 3 (ordinary q c) [(e.symm r).val,(e.symm s).val,q+a.val] ↔
      ({Sum.inl r,Sum.inl s,Sum.inr a} : Finset (Roots ⊕ Fin c.1)) ∈
        (outer (RootedNumberedGraph.graph e c)).edges := by
  rw [RootedNumberedGraph.edge_iff e c {Sum.inl r,Sum.inl s,Sum.inr a} _ rfl (by simp), mem_outer]
  simp

omit [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] in
theorem oneRoot_outer (c : Code) (r : Roots) (a b : Fin c.1) :
    Uniform.Edge 3 (ordinary q c) [(e.symm r).val,q+a.val,q+b.val] ↔
      ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ Fin c.1)) ∈
        (outer (RootedNumberedGraph.graph e c)).edges := by
  rw [RootedNumberedGraph.edge_iff e c {Sum.inl r,Sum.inr a,Sum.inr b} _ rfl (by simp), mem_outer]
  simp

omit [Inhabited Λ] in
theorem prefix_iff (input : List TapeAlphabet) (c : Code) :
    PrefixDiagramChecker.Law q (fun r => (e.symm r).val) E block
      (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
      (payload ClockedLocalSystem.terminal) (CausalLocalSystem.inputSymbols input).length
      (ClockedPrefixCodes.liftedWords ClockedLocalSystem.terminal input) c ↔
      CausalWindowSemantics.TableLaw E block (outer (RootedNumberedGraph.graph e c))
        (schema ClockedLocalSystem.terminal ClockedLocalSystem.initial)
        (CausalWindowGrammar.prefixWindow (CausalLocalSystem.inputSymbols input).length)
        (StructuralMachineWindows.liftedTable ClockedLocalSystem.terminal
          (ClockedLocalSystem.prefixTable input)) :=
  PrefixDiagramChecker.law_iff q (fun r => (e.symm r).val) E block _ _ _ c _
    (twoRoot_outer e c) (oneRoot_outer e c) _ _
    (ClockedPrefixCodes.mem_liftedWords_ofFn ClockedLocalSystem.terminal input)

theorem check_iff (input : List TapeAlphabet) (P c : Code) :
    Check e M E block input P c ↔ RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial
        ClockedLocalSystem.seed (Uniform.decode 3 P) E block
        (StructuralClockedMachineSemantics.tableRules M input))
      (RootedNumberedGraph.graph e c) := by
  rw [Check, RootedDirectChecker.free_iff, baseCodes, family_fixedGrammarCodes,
    RootedNumberedGraph.free_iff, prefix_iff,
    ClockedCompilerSemantics.free_iff]
  rfl

theorem legal_iff (input : List TapeAlphabet) (P c : Code) :
    legal e M E block input P c = true ↔ RootedGraphPatterns.Free
      (RootedRootRelabel.family e
        (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial
          ClockedLocalSystem.seed (Uniform.decode 3 P) E block
          (StructuralClockedMachineSemantics.tableRules M input))) (decode q c) := by
  classical
  rw [legal, decide_eq_true_eq, check_iff, RootedNumberedGraph.free_iff]

end TuranUniversality.Effective.ClockedRootedChecker
