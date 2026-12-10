module

public import TuranUniversality.StructuralThree.FiniteReservoirLegality
public import TuranUniversality.StructuralThree.StructuralMachineSemantics
public import TuranUniversality.StructuralThree.MacroMaximum

@[expose] public section

/-! # The actual ordinary density is at least the macro baseline

Finite legal reservoirs approximate every macro probability weighting.
Their ordinary hom-free blowups give the lower bound for the complete
unlabelled compiler. In particular the actual macro maximum is a lower
bound on every input, independently of machine halting.
-/

namespace TuranUniversality.StructuralThree.FiniteReservoirDensity

open scoped Topology
open Weighted StructuralPhysicalTypes FiniteReservoirModel Filter

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind State terminal) Module)
  (hq : 0 < Fintype.card Roots)
  (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
  {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty)
  (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (hshape : ∀ R ∈ rules, 0 < R.horizontal ∨ 0 < R.vertical)

local notation "F" => StructuralWindowCompiler.ordinaryFamily terminal initial seed P
  (codePairs S.codes) S.rootBlock rules

include hq hmodules hP hshape
theorem score_le_density (n : ℕ) (hn : 0 < n) (z : Roots → ℝ)
    (y : Kind State terminal → ℝ) (hp : ProbabilityWeights (Sum.elim z y)) :
    6*(graph S n).edgePolynomial (Sum.elim z (weights n y)) ≤ familyTuranDensity F := by
  have hfree := FiniteReservoirLegality.rooted_free terminal initial seed S n hq hmodules
    P hP rules hshape
  have hcan := RootedCanonicalPresentation.canonical_of_rooted_free _ _ hfree
  have hhom : familyHomFree F (graph S n) :=
    RootedCanonicalFamily.canonical_familyHomFree _ _ _ hcan
  exact familyTuranDensity_lower_of_homFree F (graph S n) hhom _
    (probability n hn z y hp)

theorem phi_le_density (z : Roots → ℝ) (y : Kind State terminal → ℝ)
    (hp : ProbabilityWeights (Sum.elim z y)) :
    6*S.phi z y ≤ familyTuranDensity F := by
  have hlim := (tendsto_const_nhds (x := (6:ℝ))).mul (score_tendsto S z y)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => score_le_density terminal initial seed S hq hmodules
    P hP rules hshape (n+1) (Nat.succ_pos n) z y hp

variable [Nonempty (Roots ⊕ Kind State terminal)]

theorem macro_le_density : 6*S.macroMaximum ≤ familyTuranDensity F := by
  have h := phi_le_density terminal initial seed S hq hmodules P hP rules hshape
    (fun r => S.maximumWeights (.inl r)) (fun A => S.maximumWeights (.inr A))
    (by
      have hw : Sum.elim (fun r => S.maximumWeights (.inl r))
          (fun A => S.maximumWeights (.inr A)) = S.maximumWeights := by
        funext a
        cases a <;> rfl
      rw [hw]
      exact S.maximumWeights_probability)
  exact h

end TuranUniversality.StructuralThree.FiniteReservoirDensity

namespace TuranUniversality.StructuralThree.FiniteReservoirDensity

open Turing TuranUniversality.Computation StructuralPhysicalTypes

universe u v
variable {Γ : Type u} {Q : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Q] [DecidableEq Q] [Inhabited Q]

/-- The concrete horizontal, evolution and exact input-prefix diagrams
all contain a physical horizontal arrow, including the empty tape input. -/
theorem machine_window_positive_horizontal (M : TM0.Machine Γ Q) (input : List Γ)
    (R : StructuralWindowCompiler.Rule
      (Kind (CausalLocalSystem.State Γ Q) CausalLocalSystem.terminal))
    (hR : R ∈ StructuralMachineSemantics.tableRules M input) : 0 < R.horizontal := by
  simp only [StructuralMachineSemantics.tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · norm_num [StructuralMachineSemantics.horizontalRule, StructuralMachineWindows.stateRule]
  · norm_num [StructuralMachineSemantics.machineTransitionRule,
      StructuralMachineWindows.transitionRule, StructuralMachineWindows.stateRule]
  · simp [StructuralMachineSemantics.machinePrefixRule, StructuralMachineWindows.stateRule,
      CausalLocalSystem.inputSymbols]

end TuranUniversality.StructuralThree.FiniteReservoirDensity
