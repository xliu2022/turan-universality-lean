module

public import TuranUniversality.StructuralThree.StructuralMacroCap
public import TuranUniversality.StructuralThree.StructuralDecoratedCylinder
public import TuranUniversality.StructuralThree.StructuralClockedMachineSemantics
public import TuranUniversality.StructuralThree.StructuralScoreLocalization

@[expose] public section

/-! # Actual decorated gain forces the encoded finite machine to halt

The score is the literal outer edge polynomial plus the genuine inner
coefficient at one payload. The macro cap is obtained by probability
aggregation. Finite structural and machine rules supply the phase,
cylinder, initial input, boundary walls and terminal computation.
-/

namespace TuranUniversality.StructuralThree.StructuralClockedGain

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

open scoped BigOperators
open Weighted Turing TuranUniversality.Computation StructuralPhysicalTypes
  StructuralActualScore StructuralDecoratedCylinder RootedGraphSplit
  DecodedMatchingExtraction

universe u v w a
variable {Γ : Type u} {Q : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Q] [DecidableEq Q] [Inhabited Q]
  (M : TM0.Machine Γ Q) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type a} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (Kind (ClockedLocalSystem.State Γ Q) (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))) Module)
  (hmodules : ∀ e, S.modules e = modules (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q)) e)
  (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hW : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))
      (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q)) P (codePairs S.codes) S.rootBlock
      (StructuralClockedMachineSemantics.tableRules M input)) G)
  (hcover : Covered (outer G) Finset.univ)
  (kind : Data → Kind (ClockedLocalSystem.State Γ Q) (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q)))
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs S.codes) (outer G) a = {kind a})
  [Nonempty (Roots ⊕ Kind (ClockedLocalSystem.State Γ Q) (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q)))]

include hmodules houter hW hcover hdecl in
/-- All machine semantics are discharged from actual family avoidance.
Only numerical localization of these probability weights is required. -/
theorem eval_dom_of_gain
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates (codePairs S.codes) (outer G) p =
      {payload (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))})
    (κ u v γ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u)
    (hmass : ∑ a, x a ≤ v) (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass S.rootBlock z e)
    (hgain : S.macroMaximum < score G z x κ p) :
    (TM0.eval M input).Dom := by
  have hmacro := StructuralMacroCap.rawMacro_le_maximum
    (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q))
    S hmodules kind z x hp
  obtain ⟨c, b₀, b₁, W, b, t, ht, hb, C, _⟩ :=
    phase_and_legal_cylinder_of_positive_score
      (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q)) (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q))
      P (codePairs S.codes) S.rootBlock G houter hcover kind hdecl
      (StructuralClockedMachineSemantics.tableRules M input) hW z x p
      (fun r => hp.1 (Sum.inl r)) (fun a => hp.1 (Sum.inr a)) hpayload
      S.macroMaximum κ u v γ hu hmass hγ hZ hmacro hκ hgain
  exact StructuralClockedMachineSemantics.phase_cylinder_halts M input P (codePairs S.codes)
    S.rootBlock G hW Finset.univ hcover C W

include hmodules houter hW hcover hdecl in
/-- The corresponding actual score bound when this input does not halt. -/
theorem score_le_of_not_eval_dom
    (hnot : ¬ (TM0.eval M input).Dom)
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates (codePairs S.codes) (outer G) p =
      {payload (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))})
    (κ u v γ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u)
    (hmass : ∑ a, x a ≤ v) (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass S.rootBlock z e) :
    score G z x κ p ≤ S.macroMaximum := by
  by_contra h
  exact hnot (eval_dom_of_gain M input P S hmodules G houter hW hcover kind hdecl
    z x p hp hpayload κ u v γ hu hκ hmass hγ hZ (lt_of_not_ge h))

include hmodules houter hW hcover hdecl in
/-- At fixed numerical catalogue thresholds the graph-specific mass and
root-block estimates are automatic. The remaining data are the actual
graph, its probability weights, the inner cap, and positive score. -/
theorem eval_dom_of_gain_at_thresholds
    (ε u : ℝ) (L ℓ : ℕ)
    (h : StructuralScoreLocalization.Thresholds
      (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q)) S ε u L ℓ)
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates (codePairs S.codes) (outer G) p =
      {payload (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))})
    (κ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1/6-ε)
    (hgain : S.macroMaximum < score G z x κ p) :
    (TM0.eval M input).Dom := by
  have hC := StructuralWindowCompiler.causal_avoidance
    (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q)) P (codePairs S.codes) S.rootBlock
    (StructuralClockedMachineSemantics.tableRules M input) G hW
  have hL := StructuralCausalRules.local_avoidance
    (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q)) P (codePairs S.codes) S.rootBlock G hC
  obtain ⟨hmass, hZ, hγ⟩ := StructuralScoreLocalization.localized_of_positive_score
    (ClockedLocalSystem.terminal (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.initial (Γ := Γ) (Λ := Q))
    (ClockedLocalSystem.seed (Γ := Γ) (Λ := Q)) S P hmodules G houter hL hcover kind hdecl
    ε u L ℓ h z x κ p hp hu hκ huε hgain
  exact eval_dom_of_gain M input P S hmodules G houter hW hcover kind hdecl
    z x p hp hpayload κ u _ _ hu hκ hmass hγ hZ hgain

end TuranUniversality.StructuralThree.StructuralClockedGain
