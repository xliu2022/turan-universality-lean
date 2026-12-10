module

public import TuranUniversality.StructuralThree.RootedPatternUnion
public import TuranUniversality.StructuralThree.GuardedEndpointModel

@[expose] public section

/-! # The canonical outer/inner decomposition of one actual rooted graph

For a graph on named roots and data, the outer graph consists exactly of
the edges containing a root. Its complement is the actual data-only inner
graph. Their union recovers the input graph, and the data endpoint set is
computed from the inner edges. No shape or endpoint-set premise is needed.
-/

namespace TuranUniversality.StructuralThree.RootedGraphSplit

universe u v w
variable {Roots : Type u} {Data : Type v} {Data' : Type w}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Data']

def outer (H : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 where
  edges := H.edges.filter fun e => e.toLeft.Nonempty
  uniform e he := H.uniform e (Finset.mem_filter.mp he).1

abbrev inner (H : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 :=
  GuardedEndpointModel.innerPart H

@[simp] theorem mem_outer (H : RGraph (Roots ⊕ Data) 3) (e : Finset (Roots ⊕ Data)) :
    e ∈ (outer H).edges ↔ e ∈ H.edges ∧ e.toLeft.Nonempty := Finset.mem_filter

theorem outer_isOuter (H : RGraph (Roots ⊕ Data) 3) : RootShadow.IsOuter (outer H) := by
  intro e he
  obtain ⟨_, i, hi⟩ := (mem_outer H e).mp he
  exact ⟨i, Finset.mem_toLeft.mp hi⟩

theorem inner_dataOnly (H : RGraph (Roots ⊕ Data) 3) :
    RootedPositivePatterns.DataOnly (inner H) := by
  intro e he
  exact ((GuardedEndpointModel.mem_innerPart H e).mp he).2

theorem outer_edges_subset (H : RGraph (Roots ⊕ Data) 3) : (outer H).edges ⊆ H.edges :=
  fun _ he => (Finset.mem_filter.mp he).1

theorem inner_edges_subset (H : RGraph (Roots ⊕ Data) 3) : (inner H).edges ⊆ H.edges :=
  fun _ he => (Finset.mem_filter.mp he).1

/-- Every edge belongs to exactly its actual root-shape part. -/
theorem union_parts (H : RGraph (Roots ⊕ Data) 3) :
    ProtectedPayloadGraph.union (outer H) (inner H) = H := by
  apply RGraph.ext
  ext e
  rw [ProtectedPayloadGraph.mem_union_edges, mem_outer, GuardedEndpointModel.mem_innerPart]
  by_cases he : e.toLeft = ∅ <;> simp [Finset.nonempty_iff_ne_empty, he]

theorem parts_disjoint (H : RGraph (Roots ⊕ Data) 3) :
    Disjoint (outer H).edges (inner H).edges := by
  apply Finset.disjoint_left.mpr
  intro e ho hi
  have hn := (mem_outer H e).mp ho
  have he := ((GuardedEndpointModel.mem_innerPart H e).mp hi).2
  exact hn.2.ne_empty he

theorem outer_union (G J : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J) :
    outer (ProtectedPayloadGraph.union G J) = G := by
  apply RGraph.ext
  ext e
  rw [mem_outer, ProtectedPayloadGraph.mem_union_edges]
  constructor
  · rintro ⟨he, hn⟩
    rcases he with he | he
    · exact he
    · exact False.elim (hn.ne_empty (hJ e he))
  · intro he
    obtain ⟨i, hi⟩ := hG e he
    exact ⟨Or.inl he, i, Finset.mem_toLeft.mpr hi⟩

theorem inner_union (G J : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J) :
    inner (ProtectedPayloadGraph.union G J) = J := by
  apply RGraph.ext
  ext e
  rw [GuardedEndpointModel.mem_innerPart, ProtectedPayloadGraph.mem_union_edges]
  constructor
  · rintro ⟨he, hempty⟩
    rcases he with he | he
    · obtain ⟨i, hi⟩ := hG e he
      have hi' : i ∈ e.toLeft := Finset.mem_toLeft.mpr hi
      simp [hempty] at hi'
    · exact he
  · intro he
    exact ⟨Or.inr he, hJ e he⟩

/-- The actual endpoint data set, without any external choice of U. -/
def endpointData (H : RGraph (Roots ⊕ Data) 3) : Finset Data :=
  (InnerEndpoints.endpoints (inner H)).toRight

theorem endpointData_eq (H : RGraph (Roots ⊕ Data) 3) :
    (endpointData H).image Sum.inr = InnerEndpoints.endpoints (inner H) := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_toRight.mp ha
  · intro v hv
    obtain ⟨e, he, hve⟩ := (InnerEndpoints.mem_endpoints (inner H) v).mp hv
    obtain ⟨a, rfl⟩ := (inner_dataOnly H).mem_inr he hve
    exact Finset.mem_image.mpr ⟨a, Finset.mem_toRight.mpr hv, rfl⟩

@[simp] theorem mem_endpointData (H : RGraph (Roots ⊕ Data) 3) (a : Data) :
    a ∈ endpointData H ↔ EndpointPatternLegality.HasInnerEdge (inner H) (Sum.inr a) := by
  rw [EndpointPatternLegality.hasInnerEdge_iff_mem_endpoints]
  exact Finset.mem_toRight

/-- A root-fixed data map preserves the outer/inner split automatically. -/
theorem hom_parts {H : RGraph (Roots ⊕ Data) 3} {K : RGraph (Roots ⊕ Data') 3}
    (f : Data → Data') (hf : H.IsHom K (Sum.map id f)) :
    (outer H).IsHom (outer K) (Sum.map id f) ∧
      (inner H).IsHom (inner K) (Sum.map id f) := by
  constructor
  · intro e he
    obtain ⟨hH, i, hi⟩ := (mem_outer H e).mp he
    refine (mem_outer K _).mpr ⟨hf e hH, i, ?_⟩
    apply Finset.mem_toLeft.mpr
    exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_toLeft.mp hi, rfl⟩
  · intro e he
    obtain ⟨hH, hempty⟩ := (GuardedEndpointModel.mem_innerPart H e).mp he
    refine (GuardedEndpointModel.mem_innerPart K _).mpr ⟨hf e hH, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hi)
    cases v with
    | inl j =>
        have hj : j ∈ e.toLeft := Finset.mem_toLeft.mpr hv
        simp [hempty] at hj
    | inr a => simp at heq

end TuranUniversality.StructuralThree.RootedGraphSplit
