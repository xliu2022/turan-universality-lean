module

public import TuranUniversality.StructuralThree.ActualExteriorClusters
public import TuranUniversality.StructuralThree.ActualClusterErrors
public import TuranUniversality.StructuralThree.JoinedClassPartition
public import TuranUniversality.StructuralThree.ProtectedActiveNonneighbors
public import TuranUniversality.StructuralThree.ClockedInnerRigidity

@[expose] public section

/-! # Payload and exterior classes on the original full data carrier -/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualJoinedClasses

open scoped BigOperators Classical
open ActualExteriorClusters ActualZeroPooling RootedGraphSplit JoinedClassPartition
  ActualClusterErrors ClassRepresentativeSampling ProtectedActiveNonneighbors

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]

def classOf (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) : Data → Option Data :=
  join (endpointData H) (fullClass H x)

theorem exterior_eq_compl (H : RGraph (Roots ⊕ Data) 3) :
    exterior H = Finset.univ \ endpointData H := by
  ext a
  simp only [mem_exterior, Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem crossError_eq (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    crossError (RootShadow.Adjacent H) (classOf H x) (fun a => x (.inr a)) =
      crossNonadjacentMass H (exterior H) (fun a => x (.inr a)) (fullClass H x) +
        2 * boundaryError (RootShadow.Adjacent H) (endpointData H) (fun a => x (.inr a)) := by
  rw [classOf, crossError_join]
  · congr 1
    rw [exteriorCrossError_eq, exterior_eq_compl]
    unfold crossNonadjacentMass WeightedRelationSums.pairSum
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hc : fullClass H x a = fullClass H x b <;>
      by_cases ha : RootShadow.Adjacent H a b <;> simp [hc, ha]
  · intro a b
    exact ⟨RootShadow.adjacent_symm H, RootShadow.adjacent_symm H⟩

theorem crossError_le (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    crossError (RootShadow.Adjacent H) (classOf H x) (fun a => x (.inr a)) ≤
      error H x + 2 * boundaryError (RootShadow.Adjacent H) (endpointData H) (fun a => x (.inr a)) := by
  rw [crossError_eq, error_eq_original]
  exact add_le_add (crossNonadjacentMass_le_edit H (exterior H)
    (fun a => x (.inr a)) (fun a => hx (.inr a)) (fullClass H x)) le_rfl

theorem withinQuadratic_le (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (hx : ∀ v, 0 ≤ x v) (K : Data → Data → ℝ)
    (hK : ∀ a b, K a b ≤ if RootShadow.Adjacent H a b then 1 else 0)
    (hU : ∀ a ∈ endpointData H, ∀ b ∈ endpointData H, K a b = 0) :
    withinQuadratic (classOf H x) K (fun a => x (.inr a)) ≤ (1 / 2 : ℝ) * error H x := by
  rw [classOf, withinQuadratic_join _ _ _ hU]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : exteriorKernel (endpointData H) (fullClass H x) K (fun a => x (.inr a)) ≤
      withinShadowMass H (exterior H) (fun a => x (.inr a)) (fullClass H x) := by
    rw [exteriorKernel_eq, exterior_eq_compl]
    unfold withinShadowMass WeightedRelationSums.pairSum
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    by_cases hc : fullClass H x a = fullClass H x b
    · rw [ite_eq_left hc]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK a b) (hx (.inr a))) (hx (.inr b))
      by_cases ha : RootShadow.Adjacent H a b
      · have hca : fullClass H x a = fullClass H x b ∧ RootShadow.Adjacent H a b := ⟨hc, ha⟩
        simpa only [ite_eq_left ha, mul_one, ite_eq_left hca, mul_assoc] using hh
      · simpa only [ite_eq_right ha, mul_zero, zero_mul, ite_eq_right (by tauto :
          ¬(fullClass H x a = fullClass H x b ∧ RootShadow.Adjacent H a b))] using hh
    · simp only [ite_eq_right hc, ite_eq_right (by tauto :
        ¬(fullClass H x a = fullClass H x b ∧ RootShadow.Adjacent H a b)), mul_zero, le_refl]
  apply hs.trans
  rw [error_eq_original, edit_eq]
  exact le_add_of_nonneg_right (crossNonadjacentMass_nonneg H (exterior H)
    (fun a => x (.inr a)) (fun a => hx (.inr a)) (fullClass H x))

omit [Fintype Roots] in
theorem boundaryError_eq_original (H : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) :
    boundaryError (RootShadow.Adjacent H) (endpointData H) (fun a => x (.inr a)) =
      weightedNonadjacency (outer H) RootedRandomReduction.dataVertices
        ((endpointData H).image Sum.inr) x := by
  rw [boundaryError_eq]
  unfold weightedNonadjacency
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    congr 1
    have hset : (RootedRandomReduction.dataVertices : Finset (Roots ⊕ Data)) \ (endpointData H).image Sum.inr =
        (Finset.univ \ endpointData H).image Sum.inr := by
      ext v
      cases v <;> simp [RootedRandomReduction.dataVertices]
    unfold exteriorMass
    rw [hset, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      have hbu := (Finset.mem_sdiff.mp hb).2
      have hab : a ≠ b := fun hab => hbu (hab ▸ ha)
      rw [pairUncovered_iff_not_shadow (outer H) (outer_isOuter H) a b hab]
      have hshadow : RootShadow.Adjacent (outer H) a b ↔ RootShadow.Adjacent H a b :=
        RootShadow.adjacent_outerGraph_iff H a b
      rw [propext hshadow]
      by_cases hAdj : RootShadow.Adjacent H a b <;>
        simp only [hAdj, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
    · intro a _ b _ he
      exact Sum.inr.inj he
  · intro a _ b _ he
    exact Sum.inr.inj he

end TuranUniversality.StructuralThree.ActualJoinedClasses
