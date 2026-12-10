module

public import TuranUniversality.StructuralThree.PhaseZeroEnergy

@[expose] public section

/-! # Both concrete four-position phase templates

These are actual partial-matching systems on `Fin 4`: payload 0, seed 1,
and phase ports 2 and 3. Both satisfy the local type and anchor rules, are
complete, and have strictly positive zero-defect realizations. Their actual
root-weighted defect has the manuscript's two formulas and port/root swap
symmetry.
-/

namespace TuranUniversality.StructuralThree.PhaseTemplates

open Weighted PhaseRelations PhaseCompletion
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

def sources : Finset (Fin 4) := {0, 1}
def ports : Finset (Fin 4) := {2, 3}

def J : PartialMatching sources ports where
  pairs := {(0, 2), (1, 3)}
  left_mem := by decide
  right_mem := by decide
  left_injective := by decide
  right_injective := by decide

def F : PartialMatching sources ports where
  pairs := {(0, 3), (1, 2)}
  left_mem := by decide
  right_mem := by decide
  left_injective := by decide
  right_injective := by decide

/-- `false` is G=J and `true` is G=F. -/
def system (phase : Bool) : System (Fin 4) where
  X := sources
  Y := ports
  disjoint := by decide
  payload := {0}
  payload_subset := by decide
  J := J
  F := F
  G := if phase then F else J
  opposite := by decide
  anchor := by decide

theorem connected_all (phase : Bool) (z : Fin 4) : (system phase).Connected 0 z := by
  fin_cases z
  · exact (system phase).connected_refl 0
  · exact ((system phase).connected_of_J (show (0, 2) ∈ (system phase).J.pairs by simp [system, J])).trans
      ((system phase).connected_symm
        ((system phase).connected_of_F (show (1, 2) ∈ (system phase).F.pairs by simp [system, F])))
  · exact (system phase).connected_of_J (by simp [system, J])
  · exact (system phase).connected_of_F (by simp [system, F])

theorem closed (phase : Bool) : (system phase).ClosedAt 0 := by
  intro z _
  unfold System.LeftComplete System.RightComplete
  cases phase <;> fin_cases z <;> decide

/-- Both named tuples satisfy the full actual-component certificate. -/
theorem completion (phase : Bool) : Completion (system phase) 0 1 2 3 where
  payload_mem := by cases phase <;> decide
  seed_mem := by cases phase <;> decide
  first_mem := by cases phase <;> decide
  second_mem := by cases phase <;> decide
  ports_ne := by cases phase <;> decide
  J_payload := by cases phase <;> decide
  J_seed := by cases phase <;> decide
  F_payload := by cases phase <;> decide
  F_seed := by cases phase <;> decide
  component := by
    intro z
    constructor
    · intro _
      fin_cases z <;> simp
    · intro _
      exact connected_all phase z
  phase := by cases phase <;> decide

theorem G_pairs_ne : (system false).G.pairs ≠ (system true).G.pairs := by decide

theorem systems_ne : system false ≠ system true := by
  intro h
  exact G_pairs_ne (congrArg (fun A : System (Fin 4) => A.G.pairs) h)

/-- The two concrete physical J/F squared-error expressions. -/
def dJ (x : Fin 4 → ℝ) : ℝ := (x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2
def dF (x : Fin 4 → ℝ) : ℝ := (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2

theorem J_defect (x : Fin 4 → ℝ) : J.defect x x = dJ x := by
  simp [PartialMatching.defect, PartialMatching.leftMatched, PartialMatching.rightMatched,
    J, sources, ports, dJ]

theorem F_defect (x : Fin 4 → ℝ) : F.defect x x = dF x := by
  simp [PartialMatching.defect, PartialMatching.leftMatched, PartialMatching.rightMatched,
    F, sources, ports, dF, Finset.pair_comm, add_comm]

/-- This is computed from the actual three matching defects, with the
same one-half normalization as the physical score. -/
noncomputable def weightedDefect (phase : Bool) (ZJ ZF ZG : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (ZJ * (system phase).J.defect x x + ZF * (system phase).F.defect x x +
    ZG * (system phase).G.defect x x) / 2

theorem weightedDefect_false (ZJ ZF ZG : ℝ) (x : Fin 4 → ℝ) :
    weightedDefect false ZJ ZF ZG x = ((ZJ + ZG) * dJ x + ZF * dF x) / 2 := by
  simp only [weightedDefect, system, Bool.false_eq_true, ↓reduceIte, J_defect, F_defect]
  ring

theorem weightedDefect_true (ZJ ZF ZG : ℝ) (x : Fin 4 → ℝ) :
    weightedDefect true ZJ ZF ZG x = (ZJ * dJ x + (ZF + ZG) * dF x) / 2 := by
  simp only [weightedDefect, system, ↓reduceIte, J_defect, F_defect]
  ring

theorem weightedDefect_nonneg (phase : Bool) (ZJ ZF ZG : ℝ) (x : Fin 4 → ℝ)
    (hJ : 0 ≤ ZJ) (hF : 0 ≤ ZF) (hG : 0 ≤ ZG) : 0 ≤ weightedDefect phase ZJ ZF ZG x := by
  unfold weightedDefect
  exact div_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hJ ((system phase).J.defect_nonneg x x))
    (mul_nonneg hF ((system phase).F.defect_nonneg x x)))
    (mul_nonneg hG ((system phase).G.defect_nonneg x x))) (by norm_num)

/-- Swap the two actual phase-port coordinates and leave both sources fixed. -/
def swapPorts : Fin 4 ≃ Fin 4 := Equiv.swap 2 3

def swapWeights (x : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => x (swapPorts i)

@[simp] theorem swapWeights_payload (x : Fin 4 → ℝ) : swapWeights x 0 = x 0 := by
  simp [swapWeights, swapPorts, Equiv.swap_apply_def]

@[simp] theorem swapWeights_seed (x : Fin 4 → ℝ) : swapWeights x 1 = x 1 := by
  simp [swapWeights, swapPorts, Equiv.swap_apply_def]

@[simp] theorem swapWeights_first (x : Fin 4 → ℝ) : swapWeights x 2 = x 3 := by
  simp [swapWeights, swapPorts]

@[simp] theorem swapWeights_second (x : Fin 4 → ℝ) : swapWeights x 3 = x 2 := by
  simp [swapWeights, swapPorts]

theorem swapWeights_involutive (x : Fin 4 → ℝ) : swapWeights (swapWeights x) = x := by
  funext i
  fin_cases i <;> simp

theorem swapWeights_preserves_nonneg (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∀ i, 0 ≤ swapWeights x i := fun i => hx (swapPorts i)

theorem swapWeights_preserves_mass (x : Fin 4 → ℝ) : (∑ i, swapWeights x i) = ∑ i, x i := by
  exact Equiv.sum_comp swapPorts x

theorem swapWeights_preserves_source_mass (x : Fin 4 → ℝ) :
    (∑ i ∈ sources, swapWeights x i) = ∑ i ∈ sources, x i := by
  simp [sources]

theorem swapWeights_preserves_port_mass (x : Fin 4 → ℝ) :
    (∑ i ∈ ports, swapWeights x i) = ∑ i ∈ ports, x i := by
  simp [ports, add_comm]

@[simp] theorem dJ_swap (x : Fin 4 → ℝ) : dJ (swapWeights x) = dF x := by
  simp [dJ, dF]

@[simp] theorem dF_swap (x : Fin 4 → ℝ) : dF (swapWeights x) = dJ x := by
  simp [dJ, dF]

/-- The manuscript's phase interchange holds for the actual physical
defects: swap both J/F root masses and the two port masses. -/
theorem weightedDefect_swap (phase : Bool) (ZJ ZF ZG : ℝ) (x : Fin 4 → ℝ) :
    weightedDefect (!phase) ZF ZJ ZG (swapWeights x) = weightedDefect phase ZJ ZF ZG x := by
  cases phase <;> simp only [Bool.not_false, Bool.not_true,
    weightedDefect_true, weightedDefect_false, dJ_swap, dF_swap] <;> ring

theorem uniform_defect_zero (phase : Bool) (a : ℝ) : (system phase).defect (fun _ => a) = 0 := by
  cases phase <;> simp [System.defect, system, J_defect, F_defect, dJ, dF]

/-- Each phase has an actual strictly positive probability weighting
with all three physical defects equal to zero. -/
theorem positive_zero_defect_realization (phase : Bool) :
    ∃ x : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧ (system phase).defect x = 0 := by
  refine ⟨fun _ => 1 / 4, by intro _; norm_num, ?_, uniform_defect_zero phase _⟩
  norm_num

end TuranUniversality.StructuralThree.PhaseTemplates
