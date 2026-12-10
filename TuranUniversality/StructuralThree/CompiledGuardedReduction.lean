module

public import TuranUniversality.StructuralThree.RootedGrammarCompiler
public import TuranUniversality.StructuralThree.DecodedModelNormalization

@[expose] public section

/-! # Normalized reduction while avoiding actual compiled rooted graphs

The finite family is constructed by `RootedGrammarCompiler.fullFamily`.
Avoiding it supplies both global code legality and all positive decoded
rules, including compatible coincidences of logical roles. The existing
actual-graph reducer therefore preserves this concrete finite family,
through endpoint cloning and both completion operations.

The endpoint model is still a hypothesis here. In particular this bridge
does not infer its inner forbidden-pattern condition, endpoint payload
compatibility or shadow independence merely from the rule catalogue.
Homomorphisms of the compiled graphs continue to fix the named roots and
respect the root/data partition.
-/

namespace TuranUniversality.StructuralThree.CompiledGuardedReduction

open DecodedGuardedPatterns DecodedPatternOperations
  DecodedIdentificationFamilies RootedPatternFamilies RootedGrammarCompiler

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- Exact endpoint equality already forces every inner edge to use only data. -/
theorem dataOnly_of_endpoint_eq (J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J) :
    RootedPositivePatterns.DataOnly J := by
  intro e he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hm := InnerEndpoints.edge_subset_endpoints J e he (Finset.mem_toLeft.mp hi)
  rw [← hend] at hm
  simp at hm

variable [Fintype Roots]

/-- The concrete forbidden family discharges the code and rule fields of
the semantic model used by the already proved actual-graph reducer. -/
theorem of_compiled
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (fullFamily E block L) G J) :
    DecodedModelNormalization.IsModel P E payload block (expand L) G J U := by
  obtain ⟨hc, hf⟩ := (unionFree_fullFamily_iff E block L G J hend.outer
    (dataOnly_of_endpoint_eq J U hend.endpoint_eq) hpos).mp hfree
  exact ⟨hend, (weakFree_iff_expand E block L G J).mp hf, hc⟩

/-- Return from the semantic reducer to the same actual finite graph family. -/
theorem compiled_of_model
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (h : DecodedModelNormalization.IsModel P E payload block (expand L) G J U) :
    UnionFree (fullFamily E block L) G J :=
  (unionFree_fullFamily_iff E block L G J h.endpoint.outer
    (dataOnly_of_endpoint_eq J U h.endpoint.endpoint_eq) hpos).mpr
      ⟨h.code_legal, (weakFree_iff_expand E block L G J).mpr h.rules⟩

variable [Fintype Data]

/-- Literal endpoint cloning preserves the concrete compiled family and
the unchanged inner endpoint model at the same time. -/
theorem clone
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (fullFamily E block L) G J)
    (picked : Data) (hp : picked ∈ U) :
    GuardedEndpointModel.IsModel P E payload ∅ ∅ (GuardedRootClone.graph G U picked) J U ∧
      UnionFree (fullFamily E block L) (GuardedRootClone.graph G U picked) J := by
  have h := (of_compiled hend hpos hfree).clone picked hp
  exact ⟨h.endpoint, compiled_of_model hpos h⟩

/-- Both completion operations retain the finite compiled prohibition. -/
theorem normalize
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (fullFamily E block L) G J) :
    GuardedEndpointModel.IsModel P E payload ∅ ∅
      (DecodedPatternOperations.normalize E block G) J U ∧
    UnionFree (fullFamily E block L) (DecodedPatternOperations.normalize E block G) J := by
  have h := (of_compiled hend hpos hfree).normalize
  exact ⟨h.endpoint, compiled_of_model hpos h⟩

/-- A score-nondecreasing normalized reduced graph remains free of the
same explicit finite rooted graphs. All endpoint masses, including zero,
are covered, and the actual inner graph is kept in full. -/
theorem exists_normalized_reduction
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (fullFamily E block L) G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = DecodedPatternOperations.normalize E block G ∨
        ∃ p ∈ U, H = DecodedPatternOperations.normalize E block
          (GuardedRootClone.graph G U p)) ∧
      GuardedEndpointModel.IsModel P E payload ∅ ∅ H J U ∧
      UnionFree (fullFamily E block L) H J ∧
      ActualCodeCompletion.graph E H = H ∧ RootBlockUnion.graph block H = H ∧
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
  obtain ⟨H, z, hH, hm, hc, hb, hz, hroot, hnorm, hred, hscore⟩ :=
    DecodedModelNormalization.exists_normalized_reduction (of_compiled hend hpos hfree) x hx
  exact ⟨H, z, hH, hm.endpoint, compiled_of_model hpos hm,
    hc, hb, hz, hroot, hnorm, hred, hscore⟩

/-- Only a bound on the normalized reduced compiled-family-free models
is still needed to bound all input models. No extremal bound is assumed proved. -/
theorem score_le_of_normalized_reduced_bound
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (fullFamily E block L) G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      GuardedEndpointModel.IsModel P E payload ∅ ∅ H J U →
      UnionFree (fullFamily E block L) H J →
      ActualCodeCompletion.graph E H = H → RootBlockUnion.graph block H = H →
      ProbabilityWeights z →
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) →
      (ProtectedPayloadGraph.union H J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨H, z, _, hm, hf, hc, hb, hz, _, _, hred, hscore⟩ :=
    exists_normalized_reduction hend hpos hfree x hx
  exact hscore.trans (hB H z hm hf hc hb hz hred)

end TuranUniversality.StructuralThree.CompiledGuardedReduction
