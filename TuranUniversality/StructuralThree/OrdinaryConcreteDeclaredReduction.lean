module

public import TuranUniversality.StructuralThree.OrdinaryDeclaredReduction
public import TuranUniversality.StructuralThree.ConcreteInnerGap

@[expose] public section

/-! # Fully declared normalization with the concrete compiled inner family

The coefficient cap is the proved input-independent bound for the actual
singleton compiler. Thus no inner-density or colorability estimate is an
extra hypothesis. The remaining thresholds concern only the fixed outer
root/code/module data.
-/

namespace TuranUniversality.StructuralThree.OrdinaryConcreteDeclaredReduction

open scoped BigOperators
open Weighted StructuralPhysicalTypes OrdinaryDecoratedReduction
  TuranUniversality.Computation Effective Reduction

noncomputable def epsilon : ℝ := 1/6 - ConcreteInnerGap.uniformUpper

theorem epsilon_bounds : 0 < epsilon ∧ epsilon ≤ 1/6 := by
  have h := ConcreteInnerGap.uniformUpper_bounds
  unfold epsilon
  constructor <;> linarith

theorem uniformUpper_le : ConcreteInnerGap.uniformUpper ≤ 1/6-epsilon := by
  unfold epsilon
  linarith

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  (S : ScalarData Roots (Kind State terminal) Module)
  [Nonempty (Roots ⊕ Kind State terminal)]
  (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (β : BinaryWord)

local notation "Pβ" => decodeGraph (forbiddenCompiler β)

theorem exists_fully_declared
    (R : Result (Data := Data) Pβ (codePairs S.codes) (payload terminal) S.rootBlock
      (StructuralWindowCompiler.family terminal initial seed rules))
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (L : ℕ) (h : AmbiguityThresholds S epsilon L) (hgain : S.macroMaximum < R.score) :
    ∃ (z : Roots → ℝ)
      (x : OrdinaryDeclaredReduction.DeclaredCarrier terminal initial seed Pβ S rules R → ℝ)
      (p : OrdinaryDeclaredReduction.DeclaredCarrier terminal initial seed Pβ S rules R),
      ProbabilityWeights (Sum.elim z x) ∧ R.terminal.active = some p.val.val ∧ 0 < x p ∧
      GuardedRootCode.candidates (codePairs S.codes)
        (RootedGraphSplit.outer (OrdinaryDeclaredReduction.graph terminal initial seed Pβ S rules R))
        p = {payload terminal} ∧
      R.score ≤ (OrdinaryDeclaredReduction.graph terminal initial seed Pβ S rules R).edgePolynomial
        (Sum.elim z x) + R.coefficient * (x p)^3 := by
  exact OrdinaryDeclaredReduction.exists_fully_declared terminal initial seed Pβ S rules R
    hmodules epsilon L h ConcreteInnerGap.uniformUpper ConcreteInnerGap.uniformUpper_bounds.1.le
    uniformUpper_le (ConcreteInnerGap.forbiddenCompiler_density_le β) hgain

end TuranUniversality.StructuralThree.OrdinaryConcreteDeclaredReduction
