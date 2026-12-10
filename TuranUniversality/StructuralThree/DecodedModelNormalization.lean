module

public import TuranUniversality.StructuralThree.DecodedPatternOperations
public import TuranUniversality.StructuralThree.DecodedGuardedReduction
public import TuranUniversality.StructuralThree.ActualTypeCertificates

@[expose] public section

/-! # Reduction followed by actual code and root-block completion

The rules of this model are the finite decoded rules themselves. The auxiliary
raw forbidden families used by the generic endpoint reducer are empty; no
preservation of an arbitrary raw family under edge addition is assumed.

For this precisely stated semantic model, every probability weighting admits
a score-nondecreasing reduced presentation that is a common fixed point of
actual code completion and root-block union. The entire original inner graph
is retained. This is a finite normalization theorem, not a construction of
the manuscript's full unlabelled forbidden family or its extremal profiles.
-/

namespace TuranUniversality.StructuralThree.DecodedModelNormalization

open DecodedGuardedPatterns DecodedPatternOperations

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]
  [Fintype Kind] [DecidableEq Kind]

/-- Actual endpoint conditions together with the specified finite decoded
rule list. Ordinary unlabelled compilation is a separate obligation. -/
structure IsModel (P : RGraph C 3) (E : Kind → Finset (Finset Roots))
    (payload : Kind) (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) : Prop where
  endpoint : GuardedEndpointModel.IsModel P E payload ∅ ∅ G J U
  rules : Free E block L G J
  code_legal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty

/-- The model can be introduced directly from concrete actual-graph
conditions; no edge-addition closure premise is required. -/
theorem of_conditions (P : RGraph C 3) (E : Kind → Finset (Finset Roots))
    (payload : Kind) (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hinner : P.HomFree J) (houter : RootShadow.IsOuter G)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hcodes : ∀ p ∈ U, GuardedRootCode.CodeCompatible E G p payload)
    (hrules : Free E block L G J)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    IsModel P E payload block L G J U := by
  refine ⟨⟨hend, hinner, houter, hind, hcodes, ?_⟩, hrules, hlegal⟩
  simp [EndpointPatternLegality.MixedLegal, familyHomFree, EndpointPatternLegality.MarkedFree]

namespace IsModel

variable {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
  {block : Roots → Block} {L : Finset (Pattern Kind Block)}
  {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}

theorem innerPart_homFree (h : IsModel P E payload block L G J U) :
    P.HomFree (GuardedEndpointModel.innerPart (ProtectedPayloadGraph.union G J)) :=
  h.endpoint.innerPart_homFree

variable [Fintype Roots] [Fintype Data]

omit [Fintype Data] in
/-- Global code legality forbids every member of the explicit finite
present-edge family certifying an empty actual candidate set. -/
theorem no_illegal_certificates (h : IsModel P E payload block L G J U) (a : Data) :
    ¬ ∃ I ∈ ActualTypeCertificates.illegalCertificates E,
      ActualTypeCertificates.Realized G a I :=
  (ActualTypeCertificates.nonempty_iff_no_illegal_certificate E G a).mp (h.code_legal a)

omit [Fintype Data] in
/-- Every declared type in this model has an exact bounded present-edge
certificate interpretation, with the needed code legality already proved. -/
theorem declared_iff_certificate (h : IsModel P E payload block L G J U)
    (a : Data) (k : Kind) :
    GuardedRootCode.candidates E G a = {k} ↔
      ∃ I ∈ ActualTypeCertificates.declarationCertificates E k,
        ActualTypeCertificates.Realized G a I :=
  ActualTypeCertificates.declared_iff_certificate E G a k (h.code_legal a)

/-- The original endpoint graph and every decoded rule survive actual
endpoint-row cloning, before assigning any new weights. -/
theorem clone (h : IsModel P E payload block L G J U) (picked : Data) (hp : picked ∈ U) :
    IsModel P E payload block L (GuardedRootClone.graph G U picked) J U := by
  obtain ⟨he, hf, _⟩ := DecodedGuardedReduction.clone h.endpoint block L h.rules picked hp
  refine ⟨he, hf, ?_⟩
  intro a
  rw [candidates_clone]
  exact h.code_legal _

theorem of_fixed_or_clone (h : IsModel P E payload block L G J U)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) :
    IsModel P E payload block L H J U := by
  rcases hH with rfl | ⟨p, hp, rfl⟩
  · exact h
  · exact h.clone p hp

variable [DecidableEq Block]

/-- Both edge additions preserve the full stated semantic model. -/
theorem normalize (h : IsModel P E payload block L G J U) :
    IsModel P E payload block L (DecodedPatternOperations.normalize E block G) J U := by
  apply of_conditions P E payload block L _ J U h.endpoint.endpoint_eq h.endpoint.inner_free
    (isOuter_normalize E block G h.endpoint.outer)
  · intro a ha c hc hac hadj
    exact h.endpoint.shadow_independent a ha c hc hac
      ((shadow_normalize E block G a c).mp hadj)
  · intro a ha
    exact (compatible_normalize E block G a payload).mpr (h.endpoint.endpoint_compatible a ha)
  · exact (free_normalize E block L G J).mpr h.rules
  · intro a
    rw [candidates_normalize]
    exact h.code_legal a

end IsModel

section Finite

variable [Fintype Roots] [Fintype Data] [DecidableEq Block]

/-- Edge addition retains the actual covered pairs used by finite reduction. -/
theorem reduced_normalize (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (V : Finset (Roots ⊕ Data)) (x : Roots ⊕ Data → ℝ)
    (h : FiniteDecoratedReduction.Reduced G V x) :
    FiniteDecoratedReduction.Reduced (normalize E block G) V x := by
  intro a ha c hc hxa hxc hac
  obtain ⟨e, he, hae, hce⟩ := h a ha c hc hxa hxc hac
  exact ⟨e, edges_subset_normalize E block G he, hae, hce⟩

/-- All endpoint masses, including zero mass and an empty inner graph,
admit a reduced actual model with both completion operations already fixed.
The weights still preserve roots and every surviving normalized inner graph. -/
theorem exists_normalized_reduction
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (h : IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      (H = normalize E block G ∨
        ∃ p ∈ U, H = normalize E block (GuardedRootClone.graph G U p)) ∧
      IsModel P E payload block L H J U ∧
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
  obtain ⟨K, z, hK, _, _, _, hz, hroot, hnorm, hred, hscore⟩ :=
    DecodedGuardedReduction.exists_reduction_all_masses h.endpoint block L h.rules x hx
  have hmodel : IsModel P E payload block L K J U := h.of_fixed_or_clone K hK
  refine ⟨normalize E block K, z, ?_, hmodel.normalize,
    normalize_code_fixed E block K, normalize_block_fixed E block K, hz, hroot, hnorm, ?_,
    hscore.trans (union_score_normalize E block K J z hz.1)⟩
  · rcases hK with rfl | ⟨p, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, rfl⟩
  · rcases hred with ⟨hm, hr⟩ | ⟨p, hp, hr⟩
    · exact Or.inl ⟨hm, reduced_normalize E block K _ z hr⟩
    · exact Or.inr ⟨p, hp, reduced_normalize E block K _ _ hr⟩

/-- A bound on these actual normalized reduced models suffices. The theorem
does not assume or assert the manuscript-specific extremal bound itself. -/
theorem score_le_of_normalized_reduced_bound
    {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
    {block : Roots → Block} {L : Finset (Pattern Kind Block)}
    {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}
    (h : IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      IsModel P E payload block L H J U →
      ActualCodeCompletion.graph E H = H → RootBlockUnion.graph block H = H →
      ProbabilityWeights z →
      ((innerMass (U.image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ U, FiniteDecoratedReduction.Reduced H RootedRandomReduction.dataVertices
          (RandomClone.weights z (U.image Sum.inr) (Sum.inr p))) →
      (ProtectedPayloadGraph.union H J).edgePolynomial z ≤ B) :
    (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ B := by
  obtain ⟨H, z, _, hmodel, hc, hb, hz, _, _, hred, hscore⟩ :=
    exists_normalized_reduction h x hx
  exact hscore.trans (hB H z hmodel hc hb hz hred)

end Finite

end TuranUniversality.StructuralThree.DecodedModelNormalization
