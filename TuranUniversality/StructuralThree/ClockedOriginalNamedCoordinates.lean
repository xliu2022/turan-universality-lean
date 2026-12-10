module

public import TuranUniversality.StructuralThree.ClockedResultSelection

/-! # Comparing original named masses with the completed coordinates -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedResultAmbiguity StructuralPhysicalTypes

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

variable (p : Parameters) (β : BinaryWord) (A : History p β)

abbrev Named := p.Roots ⊕ Core A ⊕ Unit

def namedCoordinate : Named p β A → ProfileCoord A
  | .inl r => .inl r
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr _) => .inr (.inr (neutral (StructuralClockedMachine.terminal p.padding)))

universe u
variable {Data : Type u} [Fintype Data] [DecidableEq Data]
  {R : ReductionResult p β (Data := Data)}

namespace Selection

variable {p β A} (C : Selection p β R A)

noncomputable def originalNamedWeight : Named p β A → ℝ
  | .inl r => R.terminal.weights (.inl r)
  | .inr (.inl i) => R.terminal.weights (.inr (C.originalEmbedding i))
  | .inr (.inr _) => ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph
      (fun c => c = {neutral (StructuralClockedMachine.terminal p.padding)})
      (fun b => R.terminal.weights (.inr b))

theorem original_named_eq (hC : C.HasBounds) (i : Named p β A) :
    C.originalNamedWeight i = (1 - ambiguity p β R) * C.weights (namedCoordinate p β A i) := by
  rcases i with r | i | _
  · exact C.root_original_eq hC r
  · exact C.core_original_eq hC i
  · exact C.neutral_original_eq hC

theorem original_named_to_normalized_dist_le (hC : C.HasBounds) :
    dist C.originalNamedWeight (C.weights ∘ namedCoordinate p β A) ≤ ambiguity p β R := by
  apply (dist_pi_le_iff (ambiguity_nonneg p β R)).mpr
  intro i
  have hw := C.probability hC
  have hnonneg : 0 ≤ C.weights (namedCoordinate p β A i) := hw.1 _
  have hle : C.weights (namedCoordinate p β A i) ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ _)).trans_eq hw.2
  rw [Real.dist_eq, C.original_named_eq hC]
  change |(1 - ambiguity p β R) * C.weights (namedCoordinate p β A i) -
    C.weights (namedCoordinate p β A i)| ≤ _
  have heq : (1 - ambiguity p β R) * C.weights (namedCoordinate p β A i) -
      C.weights (namedCoordinate p β A i) = - (ambiguity p β R * C.weights (namedCoordinate p β A i)) := by ring
  rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (ambiguity_nonneg p β R) hnonneg)]
  exact (mul_le_mul_of_nonneg_left hle (ambiguity_nonneg p β R)).trans_eq (mul_one _)

/-- The difference between original named masses and any completed
comparison target costs only ambiguity plus the finite-vector error. -/
theorem original_named_dist_le (hC : C.HasBounds) (w : ProfileCoord A → ℝ) :
    dist C.originalNamedWeight (w ∘ namedCoordinate p β A) ≤
      ambiguity p β R + dist C.weights w := by
  apply (dist_triangle _ (C.weights ∘ namedCoordinate p β A) _).trans
  apply add_le_add (C.original_named_to_normalized_dist_le hC)
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist C.weights w (namedCoordinate p β A i)

end Selection

end TuranUniversality.StructuralThree.ClockedResultClosedCore
