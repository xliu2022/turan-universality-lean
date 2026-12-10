module

public import TuranUniversality.StructuralThree.OrdinaryClockedGain
public import TuranUniversality.StructuralThree.OrdinaryConcreteDeclaredReduction
public import TuranUniversality.StructuralThree.StructuralClockedMachine

@[expose] public section

/-! # Literal WordHalts from ordinary three-uniform density excess

The inner obstruction is the already proved singleton compiler and the
outer local machine is the fixed padded universal interpreter. Every
remaining premise concerns only the fixed outer finite catalogue. Neither
a machine-correctness hypothesis nor a supplied inner-density estimate
occurs in the density theorem.

This is the nonhalting upper bound. It does not assert the reverse density
inequality, a canonical halting width, extremal-space classification,
edit stability, or primitive recursiveness of this outer compiler.
-/

namespace TuranUniversality.StructuralThree.ClockedWordHalting

open Weighted StructuralPhysicalTypes TuranUniversality.Computation Effective Reduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

universe u
variable (N : ℕ) {Roots : Type u} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind (StructuralClockedMachine.State N)
    (StructuralClockedMachine.terminal N)) Module)

/-- The actual ordinary forbidden family produced by the complete rooted
compiler. All its members are ordinary, unlabelled three-graphs. -/
noncomputable def family (β : BinaryWord) : Finset (FiniteGraph 3) :=
  RootedStrictComplete.ordinaryFamily (decodeGraph (forbiddenCompiler β))
    (codePairs S.codes) (payload (StructuralClockedMachine.terminal N)) S.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal N)
      (StructuralClockedMachine.initial N) (StructuralClockedMachine.seed N)
      (StructuralClockedMachine.rules N β))

variable [Nonempty (Roots ⊕ Kind (StructuralClockedMachine.State N)
    (StructuralClockedMachine.terminal N))]

noncomputable def threshold : ℝ := 6*S.macroMaximum

variable
  (hmodules : ∀ e, S.modules e = modules (StructuralClockedMachine.terminal N)
    (StructuralClockedMachine.initial N) (StructuralClockedMachine.seed N) e)
  (L ℓ : ℕ)
  (h : StructuralScoreLocalization.Thresholds (StructuralClockedMachine.terminal N) S
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper L ℓ)

include hmodules h in
/-- Density above the fixed threshold certifies the literal binary-word
halting predicate, with all graph normalization and semantics proved. -/
theorem wordHalts_of_density_gt (β : BinaryWord)
    (hgain : threshold N S < familyTuranDensity (family N S β)) : WordHalts β := by
  apply (StructuralClockedMachine.machine_correct N β).mp
  exact OrdinaryClockedGain.eval_dom_of_density_gt
    (StatePadding.universalMachine N) (tapeInput (encodeWord β))
    (decodeGraph (forbiddenCompiler β)) S hmodules
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper L ℓ h
    ConcreteInnerGap.uniformUpper_bounds.1.le OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (ConcreteInnerGap.forbiddenCompiler_density_le β) hgain

include hmodules h in
/-- Nonhalting inputs satisfy the ordinary three-uniform upper bound for
the same fixed finite outer catalogue and the same fixed threshold. -/
theorem density_le_of_not_wordHalts (β : BinaryWord) (hβ : ¬ WordHalts β) :
    familyTuranDensity (family N S β) ≤ threshold N S := by
  by_contra hgt
  exact hβ (wordHalts_of_density_gt N S hmodules L ℓ h β (lt_of_not_ge hgt))

end TuranUniversality.StructuralThree.ClockedWordHalting
