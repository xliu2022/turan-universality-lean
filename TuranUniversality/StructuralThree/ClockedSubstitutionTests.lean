module

public import TuranUniversality.StructuralThree.ClockedFiniteTests
public import TuranUniversality.StructuralThree.PhaseTestOuter
public import TuranUniversality.StructuralThree.PayloadSubstitutionLegality

@[expose] public section

/-! # The two exact test coordinates survive arbitrary legal inner substitution -/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  TuranUniversality.Computation Effective
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u
variable {Inner : Type u} [Fintype Inner] [DecidableEq Inner]

theorem Parameters.historySubstitution_free (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool) (n : ℕ) (J : RGraph Inner 3) (i : Inner)
    (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J) :
    RootedGraphPatterns.Free (p.rootedFamily β)
      (PayloadSubstitution.graph (p.historyReservoir β A phase n).graph (.inl payload) J) := by
  classical
  let G := (p.historyReservoir β A phase n).graph
  have hq := p.thresholds.ambiguity.roots_pos
  have hdecl (a) : GuardedRootCode.candidates (codePairs p.scalar.codes) G a =
      {(p.historyReservoir β A phase n).kind a} :=
    (p.historyReservoir β A phase n).graph_declared hq a
  have hpay : StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding) ∈
      GuardedRootCode.candidates (codePairs p.scalar.codes) G (.inl payload) := by
    rw [hdecl]
    exact Finset.mem_singleton.mpr rfl
  have hr : p.rootRepresentative none ≠ p.rootRepresentative (some 4) := by
    intro he
    have hh := congrArg p.scalar.rootBlock he
    rw [p.rootRepresentative_block, p.rootRepresentative_block] at hh
    cases hh
  exact PayloadSubstitution.rooted_free (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding))
    p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β))
    (StructuralWindowCompiler.positive _ _ _ _) G (.inl payload) J i hJ
    (SaturatedReservoirExtension.isOuter (p.historyCore β A phase) Prod.fst)
    (p.rootRepresentative none) (p.rootRepresentative (some 4)) hr hpay
    (by intro a; rw [hdecl]; exact Finset.singleton_nonempty _)
    (ClockedPhysicalCore.reservoir_rules_free (StatePadding.universalMachine p.padding)
      A.rows A.initial A.terminal A.steps (tapeInput (encodeWord β))
      ((A.rows 0).prefix_of_valid _ A.input_valid) p.scalar p.modules phase Prod.fst hq _)

theorem Parameters.historySubstitution_test_densities (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (hn : 0 < n)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (a : Inner → ℝ) (ha : ∑ i, a i = 1) :
    let G : RGraph (p.Roots ⊕ ((Vertex A.height (A.interior+2) ⊕
      FiniteCompletedScore.Reservoir p.PhysicalKinds n) ⊕ Inner)) 3 :=
      PayloadSubstitution.graph (p.historyReservoir β A phase n).graph (.inl payload) J
    let x : p.Roots ⊕ ((Vertex A.height (A.interior+2) ⊕
      FiniteCompletedScore.Reservoir p.PhysicalKinds n) ⊕ Inner) → ℝ :=
      PayloadSubstitution.weights (.inl payload) (root w)
      (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a
    (p.test phase).weightedHomDensity G x = (p.historyLabeling β A).phaseAmplitude phase w ∧
      (p.test (!phase)).weightedHomDensity G x = 0 := by
  dsimp only
  have heq (b : Bool) := p.test_weightedDensity_substitution β b
    (p.historyReservoir β A phase n).graph (.inl payload) J
    (SaturatedReservoirExtension.isOuter (p.historyCore β A phase) Prod.fst)
    (p.historySubstitution_free β A phase n J i hJ) (root w)
    (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a ha
  rw [heq phase, heq (!phase)]
  exact ⟨p.history_test_density β A phase n hn w,
    p.history_opposite_test_density β A phase n w⟩

end TuranUniversality.StructuralThree.ClockedFixedParameters
