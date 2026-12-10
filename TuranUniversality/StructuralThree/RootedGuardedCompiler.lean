module

public import TuranUniversality.StructuralThree.RootedEndpointCertificates
public import TuranUniversality.StructuralThree.CompiledGuardedReduction

@[expose] public section

/-! # One actual finite family for codes, rules and endpoint guards

The positive logical rule compiler and the two endpoint obstruction families
are combined into a single finite family of actual rooted three-graphs.
Its avoidance enforces global code legality, every compiled rule, endpoint
payload compatibility and independence of the inner endpoints in the root
shadow. The last two conditions are no longer external hypotheses of the
normalized reduction theorem in this file.

The inner graph's `P`-hom-freeness, the outer/inner presentation, and the
input finite positive logical rule list remain hypotheses. The named roots
and the root/data partition are still respected by all homomorphisms.
-/

namespace TuranUniversality.StructuralThree.RootedGuardedCompiler

open DecodedGuardedPatterns DecodedIdentificationFamilies RootedPatternFamilies
  RootedEndpointCertificates

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [Fintype Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- The finite catalogue also enforces the two positive endpoint conditions. -/
def family (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (Packed Roots) :=
  RootedGrammarCompiler.fullFamily E block L ∪
    (codeFamily E payload ∪ independenceFamily)

theorem free_family_iff (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedPatternFamilies.Free (family E payload block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      WeakFree E block L G J ∧ EndpointCompatible E payload G J ∧ EndpointIndependent G J := by
  rw [family, free_union, free_union,
    RootedGrammarCompiler.free_fullFamily_iff E block L G J hJ hpos,
    codeFree_iff_endpointCompatible E payload G J hJ,
    independenceFree_iff_endpointIndependent G J hJ]
  tauto

theorem family_outer (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (A : Packed Roots) (hA : A ∈ family E payload block L) :
    RootShadow.IsOuter A.2.outer := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact RootedGrammarCompiler.fullFamily_outer E block L A hA
  · rcases Finset.mem_union.mp hA with hA | hA
    · exact codeFamily_outer_isOuter E payload A hA
    · exact independenceFamily_outer_isOuter A hA

/-- A single actual three-graph is tested for every member of the family.
Only root fixing and preservation of the data sort restrict its homomorphisms. -/
theorem unionFree_family_iff (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    UnionFree (family E payload block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      WeakFree E block L G J ∧ EndpointCompatible E payload G J ∧ EndpointIndependent G J :=
  (unionFree_iff_free _ G J (family_outer E payload block L) hG hJ).trans
    (free_family_iff E payload block L G J hJ hpos)

/-- The endpoint obstructions add at most six data positions per pattern. -/
theorem family_order_le (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (A : Packed Roots) (hA : A ∈ family E payload block L) :
    order A ≤ Fintype.card Roots + max 6 (N + 2 * M) := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact (RootedGrammarCompiler.fullFamily_order_le E block L N M hN hM A hA).trans
      (Nat.add_le_add_left (max_le_max (by decide : 1 ≤ 6) (le_refl _)) _)
  · rcases Finset.mem_union.mp hA with hA | hA
    · rw [codeFamily_order E payload A hA]
      have h := le_max_left 6 (N + 2 * M)
      omega
    · rw [independenceFamily_order A hA]
      exact Nat.add_le_add_left (le_max_left _ _) _

/-- All finite enumeration costs, including the endpoint guards, are explicit. -/
theorem family_card_le (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block)) :
    (family E payload block L).card ≤
      ((ActualTypeCertificates.illegalCertificates E).card +
        ∑ Q ∈ L, ((Q.count + 1) * Q.count ^ Q.count) *
          RootedGrammarCompiler.choiceBound (Fintype.card Roots) Q.count Q.atoms.card) +
      (Fintype.card Roots ^ 2 + Fintype.card Roots) := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add (RootedGrammarCompiler.fullFamily_card_le E block L)
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (codeFamily_card_le E payload) independenceFamily_card_le)

/-- The finite compiled family supplies all code, rule and endpoint guard
fields. Only the actual inner forbidden-pattern condition remains separate. -/
theorem model_iff
    (P : RGraph C 3) (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    UnionFree (family E payload block L) G J ↔
      DecodedModelNormalization.IsModel P E payload block (expand L) G J U := by
  rw [unionFree_family_iff E payload block L G J houter
    (CompiledGuardedReduction.dataOnly_of_endpoint_eq J U hend) hpos]
  constructor
  · rintro ⟨hc, hrules, hcodes, hind⟩
    exact DecodedModelNormalization.of_conditions P E payload block (expand L) G J U
      hend hinner houter ((endpointIndependent_iff_on_set G J U hend).mp hind)
      ((endpointCompatible_iff_on_set E payload G J U hend).mp hcodes)
      ((weakFree_iff_expand E block L G J).mp hrules) hc
  · intro h
    exact ⟨h.code_legal, (weakFree_iff_expand E block L G J).mpr h.rules,
      (endpointCompatible_iff_on_set E payload G J U hend).mpr h.endpoint.endpoint_compatible,
      (endpointIndependent_iff_on_set G J U hend).mpr h.endpoint.shadow_independent⟩

variable [Fintype Data]

/-- The actual family, including both endpoint obstruction subfamilies,
survives endpoint-row cloning. -/
theorem clone
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (family E payload block L) G J) (picked : Data) (hp : picked ∈ U) :
    UnionFree (family E payload block L) (GuardedRootClone.graph G U picked) J := by
  have h := ((model_iff P E payload block L G J U hend hinner houter hpos).mp hfree).clone picked hp
  exact (model_iff P E payload block L _ J U hend hinner h.endpoint.outer hpos).mpr h

/-- The two actual completion operations preserve the combined family. -/
theorem normalize
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (family E payload block L) G J) :
    UnionFree (family E payload block L) (DecodedPatternOperations.normalize E block G) J := by
  have h := ((model_iff P E payload block L G J U hend hinner houter hpos).mp hfree).normalize
  exact (model_iff P E payload block L _ J U hend hinner h.endpoint.outer hpos).mpr h

/-- One concrete finite forbidden family enforces every outer decoded and
endpoint guard used by the normalized reducer. Endpoint code compatibility
and shadow independence are conclusions of avoidance, not input assumptions. -/
theorem exists_normalized_reduction
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (family E payload block L) G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = DecodedPatternOperations.normalize E block G ∨
        ∃ p ∈ U, H = DecodedPatternOperations.normalize E block
          (GuardedRootClone.graph G U p)) ∧
      GuardedEndpointModel.IsModel P E payload ∅ ∅ H J U ∧
      UnionFree (family E payload block L) H J ∧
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
    DecodedModelNormalization.exists_normalized_reduction
      ((model_iff P E payload block L G J U hend hinner houter hpos).mp hfree) x hx
  exact ⟨H, z, hH, hm.endpoint,
    (model_iff P E payload block L H J U hend hinner hm.endpoint.outer hpos).mpr hm,
    hc, hb, hz, hroot, hnorm, hred, hscore⟩

/-- A terminal bound on normalized reduced graphs avoiding the explicit
family transfers to every input satisfying the same finite prohibition. -/
theorem score_le_of_normalized_reduced_bound
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : UnionFree (family E payload block L) G J)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      GuardedEndpointModel.IsModel P E payload ∅ ∅ H J U →
      UnionFree (family E payload block L) H J →
      ActualCodeCompletion.graph E H = H → RootBlockUnion.graph block H = H →
      ProbabilityWeights z →
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) →
      (ProtectedPayloadGraph.union H J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨H, z, _, hm, hf, hc, hb, hz, _, _, hred, hscore⟩ :=
    exists_normalized_reduction hend hinner houter hpos hfree x hx
  exact hscore.trans (hB H z hm hf hc hb hz hred)

end TuranUniversality.StructuralThree.RootedGuardedCompiler
