module

public import TuranUniversality.Effective.ClockedRootedChecker
public import TuranUniversality.Effective.UniformEncoding

@[expose] public section

namespace TuranUniversality.Effective.ClockedGraphCodeChecker

open StructuralThree StructuralPhysicalTypes RootedPatternCodes
  TuranUniversality.Computation Turing

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

variable {Roots Λ : Type} [Fintype Roots] [DecidableEq Roots]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ] {q : ℕ}

theorem legal_iff (e : Fin q ≃ Roots) (M : TM0.Machine TapeAlphabet Λ)
    (E : Kind (ClockedLocalSystem.State TapeAlphabet Λ) ClockedLocalSystem.terminal →
      Finset (Finset Roots)) (block : Roots → Block) (input : List TapeAlphabet)
    (P : GraphCode) (c : Code) :
    ClockedRootedChecker.legal e M E block input (Uniform.liftThree P) c = true ↔
      RootedGraphPatterns.Free (RootedRootRelabel.family e
        (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal ClockedLocalSystem.initial
          ClockedLocalSystem.seed (decodeGraph P) E block
          (StructuralClockedMachineSemantics.tableRules M input))) (decode q c) := by
  rw [ClockedRootedChecker.legal_iff, Uniform.decode_liftThree]

end TuranUniversality.Effective.ClockedGraphCodeChecker
