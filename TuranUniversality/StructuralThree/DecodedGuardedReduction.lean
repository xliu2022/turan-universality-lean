module

public import TuranUniversality.StructuralThree.GuardedEndpointReduction
public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-! # Protected reduction with actual decoded guarded rules

The input combines the concrete endpoint-model conditions with a finite list
of rules interpreted through actual candidate sets, declared types, root-block
relations, private inner-edge certificates and guarded core inequalities.
Literal endpoint-row cloning transports these witnesses back to the original
graph. The finite protected reduction therefore preserves the decoded rules
at every leaf and for every endpoint mass.

The finite semantic rule list remains a parameter. This module does not claim
to construct the full machine-specific grammar or to compile these semantic
rules into ordinary unlabelled forbidden hypergraphs.
-/

namespace TuranUniversality.StructuralThree.DecodedGuardedReduction

open GuardedEndpointModel

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w}
  {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [Fintype Roots] [Fintype Data] [Fintype Kind] [DecidableEq Kind]
  {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
  {F : Finset (FiniteGraph 3)} {M : Finset MarkedOuterPattern}
  {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}

/-- The endpoint model and decoded rule list survive a literal clone.
P-freeness concerns the actual data-only part of the resulting union. -/
theorem clone
    (h : IsModel P E payload F M G J U)
    (block : Roots → Block) (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hfree : DecodedGuardedPatterns.Free E block L G J)
    (picked : Data) (hp : picked ∈ U) :
    IsModel P E payload F M (GuardedRootClone.graph G U picked) J U ∧
      DecodedGuardedPatterns.Free E block L (GuardedRootClone.graph G U picked) J ∧
      P.HomFree (innerPart (ProtectedPayloadGraph.union
        (GuardedRootClone.graph G U picked) J)) := by
  refine ⟨h.clone picked hp, ?_, h.cloned_innerPart_homFree picked hp⟩
  exact DecodedGuardedPatterns.free_clone E block L G J U picked h.inner_edges
    ((EndpointPatternLegality.hasInnerEdge_iff_mem_endpoints J (Sum.inr picked)).mpr
      (h.endpoint_mem picked hp)) hfree

/-- Explicit original-or-clone provenance transfers decoded freeness
without assuming it at an existentially chosen terminal graph. -/
theorem free_of_fixed_or_clone
    (h : IsModel P E payload F M G J U)
    (block : Roots → Block) (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hfree : DecodedGuardedPatterns.Free E block L G J)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) :
    DecodedGuardedPatterns.Free E block L H J := by
  rcases hH with rfl | ⟨p, hp, rfl⟩
  · exact hfree
  · exact (clone h block L hfree p hp).2.1

/-- Every finite-law leaf is an actual model satisfying the decoded rules,
with exact score and the unchanged P-free inner graph. -/
theorem certificate_terminals
    (h : IsModel P E payload F M G J U)
    (block : Roots → Block) (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hfree : DecodedGuardedPatterns.Free E block L G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (R : ProtectedRandomReduction.Certificate G RootedRandomReduction.dataVertices
      (U.image Sum.inr) (innerCoefficient J (U.image Sum.inr) x) x) :
    R.law.All (fun state =>
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) state.1 state.2
      ∃ p ∈ U, state.1 = Sum.inr p ∧ ProbabilityWeights z ∧
        IsModel P E payload F M (GuardedRootClone.graph G U p) J U ∧
        DecodedGuardedPatterns.Free E block L (GuardedRootClone.graph G U p) J ∧
        P.HomFree (innerPart (ProtectedPayloadGraph.union
          (GuardedRootClone.graph G U p) J)) ∧
        FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U p)
          RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p)) ∧
        (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
        (innerMass (U.image Sum.inr) z ≠ 0 →
          innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z =
          ProtectedRandomReduction.terminalScore G
            (innerCoefficient J (U.image Sum.inr) x) state) := by
  apply (GuardedEndpointReduction.certificate_terminals h x hx ha R).imp
  intro state hs
  obtain ⟨p, hp, hc, hz, hmodel, hred, hroots, hnorm, hscore⟩ := hs
  exact ⟨p, hp, hc, hz, hmodel, (clone h block L hfree p hp).2.1,
    hmodel.innerPart_homFree, hred, hroots, hnorm, hscore⟩

/-- The all-mass reduction preserves actual endpoint conditions and the
entire supplied decoded rule list. The proof reuses the already constructed
reduction and transports rules using its explicit outer-graph provenance. -/
theorem exists_reduction_all_masses
    (h : IsModel P E payload F M G J U)
    (block : Roots → Block) (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hfree : DecodedGuardedPatterns.Free E block L G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) ∧
      IsModel P E payload F M H J U ∧
      DecodedGuardedPatterns.Free E block L H J ∧
      P.HomFree (innerPart (ProtectedPayloadGraph.union H J)) ∧
      ProbabilityWeights z ∧
      (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
      (innerMass (U.image Sum.inr) z ≠ 0 →
        innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union H J).edgePolynomial z := by
  obtain ⟨H, z, hH, hmodel, hz, hroots, hnorm, hred, hscore⟩ :=
    GuardedEndpointReduction.exists_reduction_all_masses h x hx
  exact ⟨H, z, hH, hmodel, free_of_fixed_or_clone h block L hfree H hH,
    hmodel.innerPart_homFree, hz, hroots, hnorm, hred, hscore⟩

/-- An upper bound only on actual reduced models obeying all supplied
decoded rules suffices for the original actual union graph. -/
theorem score_le_of_reduced_bound
    (h : IsModel P E payload F M G J U)
    (block : Roots → Block) (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hfree : DecodedGuardedPatterns.Free E block L G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) →
      IsModel P E payload F M H J U →
      DecodedGuardedPatterns.Free E block L H J →
      P.HomFree (innerPart (ProtectedPayloadGraph.union H J)) →
      ProbabilityWeights z →
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) →
      (ProtectedPayloadGraph.union H J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨H, z, hH, hmodel, hdecoded, hinner, hz, _, _, hred, hscore⟩ :=
    exists_reduction_all_masses h block L hfree x hx
  exact hscore.trans (hB H z hH hmodel hdecoded hinner hz hred)

end TuranUniversality.StructuralThree.DecodedGuardedReduction
