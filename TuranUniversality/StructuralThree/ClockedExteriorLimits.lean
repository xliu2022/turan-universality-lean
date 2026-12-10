module

public import TuranUniversality.StructuralThree.ClockedExteriorAtoms

/-! # Vanishing exterior indexed square mass on varying actual carriers -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedExteriorLimits

open scoped BigOperators
open Filter Topology TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u v
variable (p : Parameters) (β : BinaryWord)
  {Index : Type v} {Data : Index → Type u}
  [∀ i, Fintype (Data i)] [∀ i, DecidableEq (Data i)]
  (G : ∀ i, RGraph (p.Roots ⊕ Data i) 3)
  (hG : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (G i))
  (hcover : ∀ i, DecodedMatchingExtraction.Covered (outer (G i)) Finset.univ)
  (x : ∀ i, Data i → ℝ) (hx : ∀ i a, 0 ≤ x i a)
  (hmass : ∀ i, ∑ a, x i a ≤ 1)
  (hanchor : ∀ i, ClockedExteriorAtoms.AnchorsZero p β (G i) (hG i) (hcover i) (x i))
  (I : ∀ i, Finset (Data i))
  (hI : ∀ i a, a ∈ I i → ∃ k : p.PhysicalKinds,
    GuardedRootCode.candidates (codePairs p.scalar.codes) (outer (G i)) a = {k} ∧
      k ≠ neutral (StructuralClockedMachine.terminal p.padding))

include hx hmass hanchor hI in
/-- Neither a common carrier nor a bound on the number of host vertices
is needed.  The weights are the original exterior coordinates. -/
theorem indexed_square_tendsto_zero (l : Filter Index)
    (hD : Tendsto (fun i => ClockedNonhaltingDefect.defect p β (G i) (hG i) (hcover i) (x i))
      l (𝓝 0)) :
    Tendsto (fun i => ∑ a ∈ I i, (x i a)^2) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i =>
      ha.trans_le (Finset.sum_nonneg (fun b _ => sq_nonneg (x i b)))
  · intro ε hε
    have ht := (tendsto_order.mp hD).2
      (ClockedExteriorAtoms.threshold p (ε / 2))
      (ClockedExteriorAtoms.threshold_pos p (ε / 2) (half_pos hε))
    exact ht.mono fun i hi =>
      (ClockedExteriorAtoms.indexed_square_le p β (G i) (hG i) (hcover i)
        (x i) (hx i) (hmass i) (hanchor i) (ε / 2) (half_pos hε) hi (I i) (hI i)).trans_lt
          (half_lt_self hε)

include hx hmass hanchor hI in
/-- In particular, the exact retained-core remainder can be paid directly
by the original score deficit.  No independently assumed defect limit
is needed. -/
theorem indexed_square_tendsto_zero_of_deficit (l : Filter Index)
    (γ : ℝ) (hγ : 0 < γ) (deficit : Index → ℝ)
    (hbudget : ∀ i, γ * ClockedNonhaltingDefect.defect p β (G i) (hG i) (hcover i) (x i) ≤ deficit i)
    (hdeficit : Tendsto deficit l (𝓝 0)) :
    Tendsto (fun i => ∑ a ∈ I i, (x i a)^2) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i =>
      ha.trans_le (Finset.sum_nonneg (fun b _ => sq_nonneg (x i b)))
  · intro ε hε
    have ht := (tendsto_order.mp hdeficit).2
      (γ * ClockedExteriorAtoms.threshold p (ε / 2))
      (mul_pos hγ (ClockedExteriorAtoms.threshold_pos p (ε / 2) (half_pos hε)))
    exact ht.mono fun i hi =>
      (ClockedExteriorAtoms.indexed_square_le_of_deficit p β (G i) (hG i) (hcover i)
        (x i) (hx i) (hmass i) (hanchor i) (ε / 2) γ (deficit i) (half_pos hε) hγ
        (hbudget i) hi (I i) (hI i)).trans_lt (half_lt_self hε)

end TuranUniversality.StructuralThree.ClockedExteriorLimits
