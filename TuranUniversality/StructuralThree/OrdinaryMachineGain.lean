module

public import TuranUniversality.StructuralThree.StructuralMachineGain
public import TuranUniversality.StructuralThree.OrdinaryDeclaredReduction
public import TuranUniversality.StructuralThree.MacroMaximumBounds

@[expose] public section

/-! # Ordinary density excess forces genuine machine halting

This theorem starts with the ordinary forbidden family. It constructs the
rooted model, retains the true inner decoration, reduces its positive
support, deletes candidate ambiguity, localizes the actual probability
weights and extracts a legal seeded cylinder. No graph-level certificate
or machine-correctness assumption is supplied by the caller.
-/

namespace TuranUniversality.StructuralThree.OrdinaryMachineGain

open scoped BigOperators
open Weighted Turing TuranUniversality.Computation StructuralPhysicalTypes
  OrdinaryDecoratedReduction RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v w a
variable {Γ : Type u} {Q : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Q] [DecidableEq Q] [Inhabited Q]


variable (M : TM0.Machine Γ Q) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type a} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (Kind (CausalLocalSystem.State Γ Q) (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q))) Module)
  (hmodules : ∀ e, S.modules e = modules (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) e)
  [Nonempty (Roots ⊕ Kind (CausalLocalSystem.State Γ Q) (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)))]


include hmodules
/-- The actual reduced score, without declarations or localization
assumptions, already forces the literal machine input to halt. -/
theorem eval_dom_of_result
    (ε u : ℝ) (L ℓ : ℕ) (h : StructuralScoreLocalization.Thresholds (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) S ε u L ℓ)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hinner : turanDensity P / 6 ≤ u)
    (R : Result (Data := Data) P (codePairs S.codes) (payload (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q))) S.rootBlock
      (StructuralWindowCompiler.family (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) (StructuralMachineSemantics.tableRules M input)))
    (hgain : S.macroMaximum < R.score) : (TM0.eval M input).Dom := by
  obtain ⟨z, x, p, hp, _, _, hkind, hscore⟩ :=
    OrdinaryDeclaredReduction.exists_fully_declared (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R
      hmodules ε L h.ambiguity u hu huε hinner hgain
  exact StructuralMachineGain.eval_dom_of_gain_at_thresholds M input P S hmodules
    (OrdinaryDeclaredReduction.graph (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    (OrdinaryDeclaredReduction.graph_isOuter (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    (OrdinaryDeclaredReduction.graph_free (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    (OrdinaryDeclaredReduction.graph_covered (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    (OrdinaryDeclaredReduction.declaredKind (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    (OrdinaryDeclaredReduction.graph_declared (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) P S (StructuralMachineSemantics.tableRules M input) R)
    ε u L ℓ h z x p hp hkind R.coefficient hu
    (R.coefficient_le_density.trans hinner) huε (hgain.trans_le hscore)

include hmodules
/-- Strict excess of the actual ordinary three-uniform Turán density
forces actual TM0 halting, under fixed finite catalogue thresholds. -/
theorem eval_dom_of_density_gt
    (ε u : ℝ) (L ℓ : ℕ) (h : StructuralScoreLocalization.Thresholds (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) S ε u L ℓ)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hinner : turanDensity P / 6 ≤ u)
    (hgain : 6*S.macroMaximum < familyTuranDensity
      (RootedStrictComplete.ordinaryFamily P (codePairs S.codes) (payload (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q))) S.rootBlock
        (StructuralWindowCompiler.family (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) (StructuralMachineSemantics.tableRules M input)))) :
    (TM0.eval M input).Dom := by
  have hB : 0 ≤ S.macroMaximum := by
    have hb := S.three_quarters_lt_six_macroMaximum L h.ambiguity.kinds_pos
      h.ambiguity.module_bound h.ambiguity.reference_size
    linarith
  obtain ⟨m, R, hR⟩ := OrdinaryDecoratedReduction.exists_result_of_lt_density P
    (codePairs S.codes) (payload (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q))) S.rootBlock
    (StructuralWindowCompiler.family (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) (StructuralMachineSemantics.tableRules M input))
    (StructuralWindowCompiler.positive (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) (StructuralMachineSemantics.tableRules M input)) S.macroMaximum hB hgain
  exact eval_dom_of_result M input P S hmodules ε u L ℓ h hu huε hinner R hR

include hmodules
/-- The nonhalting upper bound is about the ordinary unrooted family,
not a restricted class of already decoded graphs. -/
theorem density_le_of_not_eval_dom
    (ε u : ℝ) (L ℓ : ℕ) (h : StructuralScoreLocalization.Thresholds (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) S ε u L ℓ)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hinner : turanDensity P / 6 ≤ u)
    (hnot : ¬ (TM0.eval M input).Dom) :
    familyTuranDensity
      (RootedStrictComplete.ordinaryFamily P (codePairs S.codes) (payload (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q))) S.rootBlock
        (StructuralWindowCompiler.family (CausalLocalSystem.terminal (Γ := Γ) (Λ := Q)) (CausalLocalSystem.initial (Γ := Γ) (Λ := Q)) (CausalLocalSystem.seed (Γ := Γ) (Λ := Q)) (StructuralMachineSemantics.tableRules M input))) ≤ 6*S.macroMaximum := by
  by_contra hgt
  exact hnot (eval_dom_of_density_gt M input P S hmodules ε u L ℓ h hu huε hinner
    (lt_of_not_ge hgt))

end TuranUniversality.StructuralThree.OrdinaryMachineGain
