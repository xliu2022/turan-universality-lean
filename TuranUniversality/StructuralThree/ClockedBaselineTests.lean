module

public import TuranUniversality.StructuralThree.ClockedPhaseTests
public import TuranUniversality.StructuralThree.FiniteReservoirLegality
public import TuranUniversality.StructuralThree.ClockedOrdinaryDensity

@[expose] public section

/-! # Both ordinary phase tests vanish on every finite baseline model -/

namespace TuranUniversality.StructuralThree

open StructuralPhysicalTypes TuranUniversality.Computation Effective
  ClockedFixedParameters DecodedGuardedPatterns

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

namespace StructuralClockedMachineSemantics

universe u v
variable {Γ : Type u} {Λ : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]

theorem tableRules_horizontal (M : Turing.TM0.Machine Γ Λ) (input : List Γ)
    (R : StructuralWindowCompiler.Rule (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal))
    (hR : R ∈ tableRules M input) : 0 < R.horizontal := by
  simp only [tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · norm_num [horizontalRule, StructuralMachineWindows.stateRule]
  · norm_num [machineTransitionRule, StructuralMachineWindows.transitionRule,
      StructuralMachineWindows.stateRule]
  · simp [machinePrefixRule, StructuralMachineWindows.stateRule, CausalLocalSystem.inputSymbols]

end StructuralClockedMachineSemantics

namespace ClockedFixedParameters

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]

theorem payload_mem_test_left (terminal initial seed : State → Bool) (b : Bool) :
    payload terminal ∈ (modules terminal initial seed (testModule b)).leftTypes := by
  cases b <;> simp [testModule, modules]

theorem phase_mem_test_right (terminal initial seed : State → Bool) (b : Bool) :
    phase terminal ∈ (modules terminal initial seed (testModule b)).rightTypes := by
  cases b <;> simp [testModule, modules]

theorem Parameters.reservoir_rooted_free (p : Parameters) (β : BinaryWord) (n : ℕ) :
    RootedGraphPatterns.Free (p.rootedFamily β) (FiniteReservoirModel.graph p.scalar n) := by
  apply FiniteReservoirLegality.rooted_free
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) p.scalar n p.thresholds.ambiguity.roots_pos
    p.modules (decodeGraph (forbiddenCompiler β)) (forbiddenCompiler_has_edges β)
    (StructuralClockedMachine.rules p.padding β)
  intro R hR
  exact Or.inl (StructuralClockedMachineSemantics.tableRules_horizontal _ _ R hR)

theorem Parameters.test_homFree_reservoir (p : Parameters) (b : Bool) (n : ℕ) :
    (p.test b).HomFree (FiniteReservoirModel.graph p.scalar n) := by
  rintro ⟨f,hf⟩
  obtain ⟨_,d,_,hk,he,_⟩ := p.test_hom_pins [] b _ (p.reservoir_rooted_free [] n) f hf
  have htype (i : Fin 3) : (d i).1 =
      PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i := by
    have hd := FiniteReservoirModel.declared p.scalar n p.thresholds.ambiguity.roots_pos (d i)
    exact Finset.singleton_inj.mp (hd.symm.trans (hk i))
  apply FiniteReservoirModel.no_cross_relation p.scalar n (testModule b) ?_ ?_ he
  · rw [htype 0, p.modules]
    exact payload_mem_test_left _ _ _ b
  · rw [htype 1, p.modules]
    exact phase_mem_test_right _ _ _ b

/-- The conclusion concerns individual ordinary densities, so neither
coordinate can be hidden by cancellation in a difference of two tests. -/
theorem Parameters.test_weightedDensity_reservoir (p : Parameters) (b : Bool) (n : ℕ)
    (x : p.Roots ⊕ FiniteReservoirModel.Data p.PhysicalKinds n → ℝ) :
    (p.test b).weightedHomDensity (FiniteReservoirModel.graph p.scalar n) x = 0 :=
  RGraph.weightedHomDensity_eq_zero_of_homFree _ _ (p.test_homFree_reservoir b n) x

end ClockedFixedParameters

end TuranUniversality.StructuralThree
