module

public import TuranUniversality.StructuralThree.CleanedProtectedReduction

@[expose] public section

/-!
# The exact data endpoint set for cleaned protected sampling

The auxiliary positive-weight witness predicate requires an inner-edge
certificate with two positive-weight private partners. This module extracts
precisely those endpoints as an actual finite set of data vertices for the
typed root-row clone. Unweighted inner-edge certificates need no cleaning.
It also proves the exact membership equivalence: no extra certificate
assumption is needed once the carrier comes from this set.
-/

namespace TuranUniversality.StructuralThree.PositiveDataEndpointSet

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]

/-- The right-hand (data) part of the cleaned graph's actual endpoint set. -/
noncomputable def endpoints
    (J : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) : Finset Data :=
  (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x)).toRight

/-- The chosen data endpoints are exactly those with at least one fully
positive inner edge. -/
theorem mem_endpoints_iff
    (J : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) (a : Data) :
    a ∈ endpoints J x ↔ HasPositiveInnerEdge J x (Sum.inr a) := by
  classical
  simp only [endpoints, Finset.mem_toRight]
  constructor
  · exact PositiveInnerCleaning.endpoint_has_positive_edge J x
  · rintro ⟨e, he, hae, hpos⟩
    apply (InnerEndpoints.mem_endpoints (PositiveInnerCleaning.graph J x)
      (Sum.inr a)).mpr
    exact ⟨e, (PositiveInnerCleaning.mem_graph J x e).mpr ⟨he, hpos⟩, hae⟩

/-- Each cleaned inner edge consists of selected positive data endpoints,
provided the original inner graph has no roots. -/
theorem cleaned_edge_subset
    (J : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (e : Finset (Roots ⊕ Data))
    (he : e ∈ (PositiveInnerCleaning.graph J x).edges) :
    e ⊆ (endpoints J x).image Sum.inr := by
  intro v hv
  have heJ : e ∈ J.edges := PositiveInnerCleaning.graph_edges_subset J x he
  obtain ⟨a, ha, hva⟩ := Finset.mem_image.mp (hJ e heJ hv)
  have hpos : HasPositiveInnerEdge J x (Sum.inr a) := by
    have hvpos : HasPositiveInnerEdge J x v :=
      PositiveInnerCleaning.endpoint_has_positive_edge J x
        ((InnerEndpoints.mem_endpoints (PositiveInnerCleaning.graph J x) v).mpr
          ⟨e, he, hv⟩)
    exact hva.symm ▸ hvpos
  exact Finset.mem_image.mpr ⟨a, (mem_endpoints_iff J x a).mpr hpos, hva⟩

/-- The data presentation of the cleaned endpoint set has exactly the
same vertices as the original sum-type endpoint set.  The assumption that
inner edges contain only data vertices rules out any missing root endpoint. -/
theorem image_endpoints
    (J : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr) :
    (endpoints J x).image Sum.inr =
      InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x) := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    simpa only [endpoints, Finset.mem_toRight] using ha
  · intro hv
    obtain ⟨e, he, hve⟩ :=
      (InnerEndpoints.mem_endpoints (PositiveInnerCleaning.graph J x) v).mp hv
    exact cleaned_edge_subset J x U hJ e he hve

/-- The cleaned positive endpoint set is contained in the original
allowed data set, so outer independence is inherited. -/
theorem subset_original
    (J : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr) :
    endpoints J x ⊆ U := by
  intro a ha
  have hp : HasPositiveInnerEdge J x (Sum.inr a) :=
    (mem_endpoints_iff J x a).mp ha
  obtain ⟨e, he, hae, _⟩ := hp
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (hJ e he hae)
  exact (Sum.inr.inj hba) ▸ hb

/-- Literal outer-row cloning using precisely the positive endpoints
preserves all positive outer and one-marked-inner forbidden witnesses.
Zero-weight inner edges are cleaned before the operation. -/
theorem positive_clone_legal
    [Fintype Roots] [Fintype Data]
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (picked : Data) (hp : picked ∈ endpoints J x)
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M
      (GuardedRootClone.graph G (endpoints J x) picked)
      (PositiveInnerCleaning.graph J x) x := by
  have hK : ∀ e ∈ (PositiveInnerCleaning.graph J x).edges,
      e ⊆ (endpoints J x).image Sum.inr :=
    fun e he => cleaned_edge_subset J x U hJ e he
  have hpos : HasPositiveInnerEdge (PositiveInnerCleaning.graph J x)
      x (Sum.inr picked) := by
    obtain ⟨e, he, hpe, hweight⟩ := (mem_endpoints_iff J x picked).mp hp
    exact ⟨e, (PositiveInnerCleaning.mem_graph J x e).mpr ⟨he, hweight⟩,
      hpe, hweight⟩
  exact PositiveMixedLegal.clone F M G (PositiveInnerCleaning.graph J x)
    x (endpoints J x) picked hK hpos (PositiveMixedLegal.clean F M G J x hlegal)

end TuranUniversality.StructuralThree.PositiveDataEndpointSet
