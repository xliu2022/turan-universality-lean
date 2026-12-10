module

public import TuranUniversality.StructuralThree.RootedPatternFlattening
public import TuranUniversality.StructuralThree.RootedInnerObstructions
public import TuranUniversality.StructuralThree.RootedGuardedCompiler
public import TuranUniversality.StructuralThree.RootedGraphSplit
public import TuranUniversality.StructuralThree.RootedGraphWitnesses

@[expose] public section

/-! # The complete finite rooted family for a supplied inner graph and grammar

The inner forbidden graph is included in the actual finite catalogue.
Given one graph on named roots and data, its outer/inner decomposition and
its endpoint set are computed from its edges. Avoidance of the catalogue is
exactly the full semantic model needed by the normalized reducer.

Thus neither inner hom-freeness, endpoint guards, code legality, separate
edge-shape proofs nor an externally supplied endpoint set are assumptions
of the final reduction theorem. The code table and finite positive grammar
remain inputs. This file still fixes all named roots and the data sort;
it does not assert ordinary unlabelled root elimination.
-/

namespace TuranUniversality.StructuralThree.RootedCompleteCompiler

open DecodedGuardedPatterns DecodedIdentificationFamilies RootedGraphSplit

universe u v w t s
variable {Roots : Type u} {Data : Type v} {Data' : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Data']
  [Fintype Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- One actual finite rooted family, including the entire inner test. -/
def family {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (RootedGraphPatterns.Packed Roots) :=
  RootedInnerObstructions.family P ∪
    RootedPatternFlattening.flattenFamily (RootedGuardedCompiler.family E payload block L)

/-- The two independently constructed parts have exactly the intended joint meaning. -/
theorem free_family_union_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J) :
    RootedGraphPatterns.Free (family P E payload block L) (ProtectedPayloadGraph.union G J) ↔
      P.HomFree J ∧ RootedPatternFamilies.UnionFree (RootedGuardedCompiler.family E payload block L) G J := by
  rw [family, RootedGraphPatterns.free_union,
    RootedInnerObstructions.free_family_iff P G J hG hJ,
    RootedPatternFlattening.free_flattenFamily_iff_unionFree]

/-- With a specified presentation, the finite catalogue is exactly the
full previous semantic model, including its inner forbidden-pattern field. -/
theorem model_iff_union {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hend : U.image Sum.inr = InnerEndpoints.endpoints J)
    (hG : RootShadow.IsOuter G) (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedGraphPatterns.Free (family P E payload block L) (ProtectedPayloadGraph.union G J) ↔
      DecodedModelNormalization.IsModel P E payload block (expand L) G J U := by
  rw [free_family_union_iff P E payload block L G J hG
    (CompiledGuardedReduction.dataOnly_of_endpoint_eq J U hend)]
  constructor
  · rintro ⟨hinner, hfree⟩
    exact (RootedGuardedCompiler.model_iff P E payload block L G J U hend hinner hG hpos).mp hfree
  · intro h
    exact ⟨h.endpoint.inner_free,
      (RootedGuardedCompiler.model_iff P E payload block L G J U hend
        h.endpoint.inner_free hG hpos).mpr h⟩

/-- A single input graph determines all shapes and its exact inner endpoints.
No independent inner hom-freeness premise remains. -/
theorem model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (H : RGraph (Roots ⊕ Data) 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedGraphPatterns.Free (family P E payload block L) H ↔
      DecodedModelNormalization.IsModel P E payload block (expand L)
        (outer H) (inner H) (endpointData H) := by
  simpa only [union_parts] using
    (model_iff_union P E payload block L (outer H) (inner H) (endpointData H)
      (endpointData_eq H) (outer_isOuter H) hpos)

/-- The semantic model now inherits actual inverse-homomorphism closure
from the positive graph catalogue, with the same named roots. -/
theorem model_of_hom {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph (Roots ⊕ Data) 3)
    (H : RGraph (Roots ⊕ Data') 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (f : Data → Data') (hf : G.IsHom H (Sum.map id f))
    (h : DecodedModelNormalization.IsModel P E payload block (expand L)
      (outer H) (inner H) (endpointData H)) :
    DecodedModelNormalization.IsModel P E payload block (expand L)
      (outer G) (inner G) (endpointData G) := by
  apply (model_iff P E payload block L G hpos).mp
  exact RootedGraphPatterns.free_of_hom _ G H f hf ((model_iff P E payload block L H hpos).mpr h)

/-- Exact source numbering preserves the earlier bounds; adding the inner
graph costs at most n data positions in one additional pattern. -/
theorem family_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (A : RootedGraphPatterns.Packed Roots) (hA : A ∈ family P E payload block L) :
    RootedGraphPatterns.order A ≤ Fintype.card Roots + max n (max 6 (N + 2 * M)) := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact (RootedInnerObstructions.family_order_le P A hA).trans
      (Nat.add_le_add_left (le_max_left _ _) _)
  · have hb := RootedPatternFlattening.order_mem_flattenFamily_le
      (RootedGuardedCompiler.family E payload block L) _
      (RootedGuardedCompiler.family_order_le E payload block L N M hN hM) hA
    exact hb.trans (Nat.add_le_add_left (le_max_right _ _) _)

theorem family_card_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    (family P E payload block L).card ≤ 1 + (RootedGuardedCompiler.family E payload block L).card := by
  apply (Finset.card_union_le _ _).trans
  rw [RootedInnerObstructions.family_card]
  exact Nat.add_le_add_left (RootedPatternFlattening.card_flattenFamily_le _) 1

/-- Failure of the complete catalogue has an actual bounded subgraph witness. -/
theorem bounded_failure {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ Q ∈ L, Q.count ≤ N) (hM : ∀ Q ∈ L, Q.atoms.card ≤ M)
    (H : RGraph (Roots ⊕ Data) 3)
    (h : ¬ RootedGraphPatterns.Free (family P E payload block L) H) :
    ∃ S : Finset Data,
      Fintype.card (Roots ⊕ ↥S) ≤ Fintype.card Roots + max n (max 6 (N + 2 * M)) ∧
      ¬ RootedGraphPatterns.Free (family P E payload block L) (RootedGraphWitnesses.restrictData H S) :=
  RootedGraphWitnesses.bounded_failure _ _
    (family_order_le P E payload block L N M hN hM) H h

variable [Fintype Data]

/-- The full rooted graph compiler now feeds the actual normalized reducer
using only family avoidance, positivity of the supplied rule list, and a
probability weighting. The inner graph and its endpoint set are read from H. -/
theorem exists_normalized_reduction {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (H : RGraph (Roots ⊕ Data) 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : RootedGraphPatterns.Free (family P E payload block L) H)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      inner K = inner H ∧
      RootedGraphPatterns.Free (family P E payload block L) K ∧
      (outer K = DecodedPatternOperations.normalize E block (outer H) ∨
        ∃ p ∈ endpointData H, outer K = DecodedPatternOperations.normalize E block
          (GuardedRootClone.graph (outer H) (endpointData H) p)) ∧
      ActualCodeCompletion.graph E (outer K) = outer K ∧
      RootBlockUnion.graph block (outer K) = outer K ∧
      ProbabilityWeights z ∧
      (∀ i : Roots, z (Sum.inl i) = x (Sum.inl i)) ∧
      (innerMass ((endpointData H).image Sum.inr) z ≠ 0 →
        innerWeights ((endpointData H).image Sum.inr) z =
          innerWeights ((endpointData H).image Sum.inr) x) ∧
      ((innerMass ((endpointData H).image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ endpointData H,
          FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices
            (RandomClone.weights z ((endpointData H).image Sum.inr) (Sum.inr p))) ∧
      H.edgePolynomial x ≤ K.edgePolynomial z := by
  obtain ⟨G, z, hG, hm, hc, hb, hz, hroot, hnorm, hred, hscore⟩ :=
    DecodedModelNormalization.exists_normalized_reduction
      ((model_iff P E payload block L H hpos).mp hfree) x hx
  have hout := outer_union G (inner H) hm.endpoint.outer (inner_dataOnly H)
  refine ⟨ProtectedPayloadGraph.union G (inner H), z,
    inner_union G (inner H) hm.endpoint.outer (inner_dataOnly H), ?_, ?_, ?_, ?_,
    hz, hroot, hnorm, ?_, ?_⟩
  · exact (model_iff_union P E payload block L G (inner H) (endpointData H)
      (endpointData_eq H) hm.endpoint.outer hpos).mpr hm
  · simpa only [hout] using hG
  · simpa only [hout] using hc
  · simpa only [hout] using hb
  · simpa only [hout] using hred
  · simpa only [union_parts] using hscore

/-- A bound proved for these actual normalized reduced family-free graphs
transfers to all inputs. The extremal bound itself is still a separate proof. -/
theorem score_le_of_normalized_reduced_bound {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (H : RGraph (Roots ⊕ Data) 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : RootedGraphPatterns.Free (family P E payload block L) H)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (B : ℝ)
    (hB : ∀ (K : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      inner K = inner H → RootedGraphPatterns.Free (family P E payload block L) K →
      ActualCodeCompletion.graph E (outer K) = outer K →
      RootBlockUnion.graph block (outer K) = outer K → ProbabilityWeights z →
      ((innerMass ((endpointData H).image Sum.inr) z = 0 ∧
          FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices z) ∨
        ∃ p ∈ endpointData H,
          FiniteDecoratedReduction.Reduced (outer K) RootedRandomReduction.dataVertices
            (RandomClone.weights z ((endpointData H).image Sum.inr) (Sum.inr p))) →
      K.edgePolynomial z ≤ B) : H.edgePolynomial x ≤ B := by
  obtain ⟨K, z, hi, hf, _, hc, hb, hz, _, _, hred, hscore⟩ :=
    exists_normalized_reduction P E payload block L H hpos hfree x hx
  exact hscore.trans (hB K z hi hf hc hb hz hred)

end TuranUniversality.StructuralThree.RootedCompleteCompiler
