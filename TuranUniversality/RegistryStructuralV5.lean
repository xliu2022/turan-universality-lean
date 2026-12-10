module

public import TuranUniversality.StructuralThree.ClockedFiniteTemplateApproximation

@[expose] public section

/-! # Completed strengthened Theorem 1.3

This public entry proves the independently stated V5 target without
any additional hypotheses.  The original V4 statement and proof remain
unchanged.  Theorem 1.4 is outside the scope of this result.
-/

namespace TuranUniversality.Registry

/-- The literal full strengthened Theorem 1.3, including every rank `r ≥ 3`,
original-vertex nonhalting edit stability and exhaustion by two complete
inner-extremal phase images in the halting branch. -/
theorem structural_v5_main_theorem : structuralV5Statement :=
  StructuralThree.ClockedFiniteTemplateApproximation.structuralV5Statement

/-- The same actual primitive-recursive inner compiler is used at every rank. -/
theorem structural_v5_for_actual_inner : StructuralV5.StatementFor forbiddenCompiler :=
  StructuralThree.ClockedV5Assembly.statementFor StructuralThree.ClockedFixedParameters.fixed
    (StructuralThree.ClockedFiniteTemplateApproximation.reverseInclusion
      StructuralThree.ClockedFixedParameters.fixed)

end TuranUniversality.Registry
