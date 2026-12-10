module

public import TuranUniversality.StructuralThree.ClockedGlobalUpper

/-! # The macro value bounds all actual original scores on a nonhalting input -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedNonhaltingBounds

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u v

theorem decorated (p : Parameters) (β : BinaryWord) (hβ : ¬ WordHalts β) :
    DecoratedUpperBound.{u} p β p.scalar.macroMaximum := by
  intro Data _ _ G houter hG hcover kind hdecl z x a hp hpay κ hκ
  apply le_of_not_gt
  intro hgain
  apply hβ
  apply (p.machine_correct β).mp
  exact StructuralClockedGain.eval_dom_of_gain_at_thresholds
    (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    (decodeGraph (forbiddenCompiler β)) p.scalar p.modules G houter hG hcover kind hdecl
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
    (2 * p.moduleHalf) (2 * p.moduleHalf) p.thresholds z x a hp hpay κ
    ConcreteInnerGap.uniformUpper_bounds.1.le
    (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β))
    OrdinaryConcreteDeclaredReduction.uniformUpper_le hgain

theorem rooted (p : Parameters) (β : BinaryWord) (hβ : ¬ WordHalts β)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    H.edgePolynomial x ≤ p.scalar.macroMaximum :=
  ClockedGlobalUpper.rooted_score_le p β p.scalar.macroMaximum le_rfl
    (decorated p β hβ) H hH x hx

theorem ordinary (p : Parameters) (β : BinaryWord) (hβ : ¬ WordHalts β)
    {V : Type v} [Fintype V] [DecidableEq V]
    (G : RGraph V 3) (hG : familyFree (ClockedWordHalting.family p.padding p.scalar β) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ p.scalar.macroMaximum :=
  ClockedGlobalUpper.ordinary_score_le p β p.scalar.macroMaximum le_rfl
    (decorated p β hβ) G hG x hx

end TuranUniversality.StructuralThree.ClockedNonhaltingBounds
