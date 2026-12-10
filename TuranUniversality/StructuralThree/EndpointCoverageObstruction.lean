module

public import TuranUniversality.StructuralThree.DecodedModelNormalization
public import TuranUniversality.StructuralThree.DecodedMatchingExtraction
public import TuranUniversality.StructuralThree.RootedStrictComplete

@[expose] public section

/-! # Why protected reduction covers the coarse support

Actual inner endpoints are independent in the root shadow. If all of them
were pair-covered in that shadow, there would be at most one endpoint and
the inner three-graph would be empty. Thus pair coverage for a marked model
must be imposed after pooling its inner endpoints into a decorated position,
not on the full carrier retaining every inner vertex.
-/

namespace TuranUniversality.StructuralThree.EndpointCoverageObstruction

open DecodedMatchingExtraction RootedGraphSplit

universe u v w t s
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]

theorem endpoints_card_le_one (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hcover : Covered G U) : U.card ≤ 1 := by
  by_contra hn
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  exact hind a ha b hb hab (hcover a ha b hb hab)

theorem inner_edges_empty_of_endpoint_coverage
    (P : RGraph C 3) (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : GuardedEndpointModel.IsModel P E payload F M G J U)
    (hcover : Covered G U) : J.edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hcard := (Finset.card_le_card (h.inner_edges e he)).trans Finset.card_image_le
  rw [J.uniform e he] at hcard
  have := endpoints_card_le_one G U h.shadow_independent hcover
  omega

variable [Fintype Data]

theorem inner_edges_empty_of_full_coverage
    (P : RGraph C 3) (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : GuardedEndpointModel.IsModel P E payload F M G J U)
    (hcover : Covered G Finset.univ) : J.edges = ∅ :=
  inner_edges_empty_of_endpoint_coverage P E payload F M G J U h
    (fun a _ b _ hab => hcover a (Finset.mem_univ a) b (Finset.mem_univ b) hab)

variable [Fintype Roots] [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- This applies to the actual strict compiled catalogue, including the
causal/window catalogues used in the score-to-cylinder interface. -/
theorem compiled_inner_edges_empty {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (DecodedGuardedPatterns.Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (H : RGraph (Roots ⊕ Data) 3)
    (hfree : RootedGraphPatterns.Free (RootedStrictComplete.rootedFamily P E payload block L) H)
    (hcover : Covered (outer H) Finset.univ) : (inner H).edges = ∅ := by
  have hm := (RootedStrictComplete.model_iff P E payload block L H hpos).mp hfree
  exact inner_edges_empty_of_full_coverage P E payload ∅ ∅
    (outer H) (inner H) (endpointData H) hm.endpoint hcover

end TuranUniversality.StructuralThree.EndpointCoverageObstruction
