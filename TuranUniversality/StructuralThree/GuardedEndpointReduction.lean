module

public import TuranUniversality.StructuralThree.GuardedEndpointModel
public import TuranUniversality.StructuralThree.EndpointProtectedReduction

@[expose] public section

/-! # Reduction preserving all actual endpoint-model conditions

The finite protected reduction now carries the inner forbidden-pattern
condition and payload endpoint code as well as outer shape, endpoint
independence, and the parameterized finite mixed grammar. The output keeps
the entire original inner graph. Its outer graph is explicitly either the
original graph or a literal endpoint-row clone, allowing additional proved
invariants to be transported without postulating them at the terminal state.

No completion of the manuscript's full typed causal grammar or classification
of reduced models is asserted in this module.
-/

namespace TuranUniversality.StructuralThree.GuardedEndpointReduction

open GuardedEndpointModel

universe u v w t
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [Fintype Roots] [Fintype Data]
  {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
  {F : Finset (FiniteGraph 3)} {M : Finset MarkedOuterPattern}
  {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}

/-- Every finite-law leaf preserves the entire endpoint model, including
P-freeness of the unchanged inner graph and the permitted payload code. -/
theorem certificate_terminals
    (h : IsModel P E payload F M G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (R : ProtectedRandomReduction.Certificate G RootedRandomReduction.dataVertices
      (U.image Sum.inr) (innerCoefficient J (U.image Sum.inr) x) x) :
    R.law.All (fun s =>
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) s.1 s.2
      ∃ p ∈ U, s.1 = Sum.inr p ∧ ProbabilityWeights z ∧
        IsModel P E payload F M (GuardedRootClone.graph G U p) J U ∧
        FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U p)
          RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p)) ∧
        (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
        (innerMass (U.image Sum.inr) z ≠ 0 →
          innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z =
          ProtectedRandomReduction.terminalScore G
            (innerCoefficient J (U.image Sum.inr) x) s) := by
  apply (EndpointProtectedReduction.certificate_terminals F M G J U x hx ha
    h.outer h.inner_edges h.endpoint_mem h.mixed_legal R).imp
  intro s hs
  obtain ⟨p, hp, hc, hz, _, hred, hroots, hnorm, hscore⟩ := hs
  exact ⟨p, hp, hc, hz, h.clone p hp, hred, hroots, hnorm, hscore⟩

/-- All endpoint masses admit an actual reduced presentation with every
recorded model condition preserved. The outer graph's exact provenance is
retained in the conclusion, not hidden by an unrestricted existential. -/
theorem exists_reduction_all_masses
    (h : IsModel P E payload F M G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) ∧
      IsModel P E payload F M H J U ∧ ProbabilityWeights z ∧
      (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
      (innerMass (U.image Sum.inr) z ≠ 0 →
        innerWeights (U.image Sum.inr) z = innerWeights (U.image Sum.inr) x) ∧
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union H J).edgePolynomial z := by
  by_cases ha : innerMass (U.image Sum.inr) x = 0
  · obtain ⟨z, hz, hred, hroots, hzero, _, hscore⟩ :=
      EndpointUnmarkedReduction.exists_reduction F M G J U x hx h.inner_edges
        h.atMostOne ha h.mixed_legal
    have hm : innerMass (U.image Sum.inr) z = 0 := Finset.sum_eq_zero hzero
    exact ⟨G, z, Or.inl rfl, h, hz, hroots,
      fun hne => False.elim (hne hm), Or.inl ⟨hm, hred⟩, hscore⟩
  · have hpos : 0 < innerMass (U.image Sum.inr) x :=
      lt_of_le_of_ne (innerMass_nonneg _ x (fun v _ => hx.1 v)) (Ne.symm ha)
    obtain ⟨p, hp, z, hz, _, hred, hroots, hnorm, hscore⟩ :=
      EndpointProtectedReduction.exists_reduction F M G J U x hx hpos
        h.outer h.inner_edges h.endpoint_mem h.atMostOne h.mixed_legal
    exact ⟨GuardedRootClone.graph G U p, z, Or.inr ⟨p, hp, rfl⟩,
      h.clone p hp, hz, hroots, hnorm, Or.inr ⟨p, hp, hred⟩, hscore⟩

/-- A bound on actual reduced endpoint models transfers to the original
model. The bound may use the explicit original-or-clone provenance to
transport additional invariants proved elsewhere. -/
theorem score_le_of_reduced_bound
    (h : IsModel P E payload F M G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) →
      IsModel P E payload F M H J U → ProbabilityWeights z →
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) →
      (ProtectedPayloadGraph.union H J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨H, z, hH, hmodel, hz, _, _, hred, hscore⟩ :=
    exists_reduction_all_masses h x hx
  exact hscore.trans (hB H z hH hmodel hz hred)

end TuranUniversality.StructuralThree.GuardedEndpointReduction
