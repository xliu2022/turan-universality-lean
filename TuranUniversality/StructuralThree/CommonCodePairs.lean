module

public import TuranUniversality.StructuralThree.ClockedFramePinning

@[expose] public section

/-! # Root pairs allowed by every physical code

At a fixed root each missing matching excludes at most one other root.
The actual fixed catalogue has more roots than the number of types plus
one, so every root belongs to a pair allowed by all codes. These pairs
remain present after code completion even at ambiguous data vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree

open Weighted
open scoped BigOperators

universe u v w
variable {Roots : Type u} {Kinds : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]

omit [DecidableEq Kinds] in
theorem exists_common_code_pair (C : CodeSystem Roots Kinds)
    (hq : Fintype.card Kinds + 1 < Fintype.card Roots) (r : Roots) :
    ∃ s : Roots, r ≠ s ∧ ∀ A : Kinds, ({r,s} : Finset Roots) ∈ codePairs C A := by
  let B : Finset Roots := Finset.univ.biUnion (fun A : Kinds =>
    Finset.univ.filter ((C.missing A).graph.Adj r))
  have hB : B.card ≤ Fintype.card Kinds := by
    calc
      B.card ≤ ∑ A : Kinds, (Finset.univ.filter ((C.missing A).graph.Adj r)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _A : Kinds, 1 := Finset.sum_le_sum
        (fun A _ => (C.missing A).graph_degree_le_one Finset.univ r)
      _ = _ := by simp
  have hsmall : (insert r B).card < (Finset.univ : Finset Roots).card := by
    have h := Finset.card_insert_le r B
    rw [Finset.card_univ]
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hrs : r ≠ s := by
    intro h
    exact hs (h ▸ Finset.mem_insert_self r B)
  refine ⟨s,hrs,?_⟩
  intro A
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hrs⟩,?_⟩
  intro hp
  have hadj := ((C.missing A).pair_mem_iff_graph r s).mp hp
  exact hs (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨A,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj⟩⟩))

variable {Data : Type w} [Fintype Data] [DecidableEq Data]

theorem common_code_pair_in_completion (C : CodeSystem Roots Kinds)
    (G : RGraph (Roots ⊕ Data) 3) (r s : Roots) (hrs : r ≠ s)
    (hpair : ∀ A : Kinds, ({r,s} : Finset Roots) ∈ codePairs C A) (d : Data) :
    ({Sum.inl r,Sum.inl s,Sum.inr d} : Finset (Roots ⊕ Data)) ∈
      (ActualCodeCompletion.graph (codePairs C) G).edges := by
  apply (ActualRootedLinks.rootPair_mem _ r s d).mp
  rw [ActualCodeCompletion.graph_rootLink]
  exact (CodeCandidates.mem_completion _ _ _ _).mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hrs⟩,
      fun A _ => hpair A⟩

end TuranUniversality.StructuralThree

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

theorem Parameters.roots_more_than_types (p : Parameters) :
    Fintype.card p.PhysicalKinds + 1 < Fintype.card p.Roots := by
  have hm := p.thresholds.ambiguity.kinds_pos
  have hq := p.thresholds.ambiguity.reference_size
  change 0 < Fintype.card p.PhysicalKinds at hm
  change 16 * referenceErrorConstant (Fintype.card p.PhysicalKinds)
    (Fintype.card StructuralPhysicalTypes.Module) (2*p.moduleHalf) ≤ Fintype.card p.Roots at hq
  have hc : Fintype.card p.PhysicalKinds ≤
      referenceErrorConstant (Fintype.card p.PhysicalKinds)
        (Fintype.card StructuralPhysicalTypes.Module) (2*p.moduleHalf) := by
    unfold referenceErrorConstant
    omega
  omega

theorem Parameters.common_code_pair (p : Parameters) (r : p.Roots) :
    ∃ s : p.Roots, r ≠ s ∧ ∀ A : p.PhysicalKinds,
      ({r,s} : Finset p.Roots) ∈ codePairs p.scalar.codes A :=
  exists_common_code_pair p.scalar.codes p.roots_more_than_types r

end TuranUniversality.StructuralThree.ClockedFixedParameters
