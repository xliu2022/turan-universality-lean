module

public import TuranUniversality.StructuralThree.EndpointPatternLegality
public import TuranUniversality.StructuralThree.GuardedRootCode
public import TuranUniversality.StructuralThree.RootShadowEndpointBridge

@[expose] public section

/-! # The actual endpoint conditions of a finite guarded model

This predicate records the actual outer and inner graphs, the exact inner
endpoint set, the inner forbidden-pattern condition, and the permitted
payload root code. It also records outer-edge shape, root-shadow independence,
and the existing two finite edge-positive forbidden families. These conditions
are simultaneously preserved by literal endpoint-row cloning.

The finite families `F` and `M` remain parameters. This predicate does not
assert that the manuscript's entire typed causal grammar has already been
compiled into those families. No vertex weight occurs in these conditions.
-/

namespace TuranUniversality.StructuralThree.GuardedEndpointModel

universe u v w t
variable {Roots : Type u} {Data : Type v} {C : Type w} {Kind : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq C]

/-- Exact endpoint equality is equivalent to the two support conditions
used separately by the finite protected reducer. -/
theorem endpoint_eq_iff (J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) :
    U.image Sum.inr = InnerEndpoints.endpoints J ↔
      (∀ e ∈ J.edges, e ⊆ U.image Sum.inr) ∧
      (∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J) := by
  constructor
  · intro h
    constructor
    · intro e he
      rw [h]
      exact InnerEndpoints.edge_subset_endpoints J e he
    · intro p hp
      rw [← h]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · rintro ⟨hJ, hU⟩
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact hU p hp
    · exact (InnerEndpoints.endpoints_subset_iff J (U.image Sum.inr)).mpr hJ

/-- The endpoint part of a guarded finite presentation. Every field is a
concrete property of the two actual finite graphs and their exact endpoints. -/
structure IsModel
    (P : RGraph C 3) (E : Kind → Finset (Finset Roots)) (payload : Kind)
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) : Prop where
  endpoint_eq : U.image Sum.inr = InnerEndpoints.endpoints J
  inner_free : P.HomFree J
  outer : RootShadow.IsOuter G
  shadow_independent : RootShadowEndpointBridge.ShadowIndependent G U
  endpoint_compatible : ∀ p ∈ U, GuardedRootCode.CodeCompatible E G p payload
  mixed_legal : EndpointPatternLegality.MixedLegal F M G J

/-- Extract the data-only edges from an actual graph, keeping the same
vertex carrier. There is no quotient of the inner graph. -/
def innerPart (H : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 where
  edges := H.edges.filter (fun e => e.toLeft = ∅)
  uniform e he := H.uniform e (Finset.mem_filter.mp he).1

@[simp] theorem mem_innerPart (H : RGraph (Roots ⊕ Data) 3)
    (e : Finset (Roots ⊕ Data)) :
    e ∈ (innerPart H).edges ↔ e ∈ H.edges ∧ e.toLeft = ∅ :=
  Finset.mem_filter

namespace IsModel

variable {P : RGraph C 3} {E : Kind → Finset (Finset Roots)} {payload : Kind}
  {F : Finset (FiniteGraph 3)} {M : Finset MarkedOuterPattern}
  {G J : RGraph (Roots ⊕ Data) 3} {U : Finset Data}

/-- Every original inner edge lies in the exact endpoint set. -/
theorem inner_edges (h : IsModel P E payload F M G J U) :
    ∀ e ∈ J.edges, e ⊆ U.image Sum.inr :=
  ((endpoint_eq_iff J U).mp h.endpoint_eq).1

/-- Every selected endpoint has an actual inner edge, even at zero weight. -/
theorem endpoint_mem (h : IsModel P E payload F M G J U) :
    ∀ p ∈ U, Sum.inr p ∈ InnerEndpoints.endpoints J :=
  ((endpoint_eq_iff J U).mp h.endpoint_eq).2

/-- The named endpoint set is recovered from the actual inner graph. -/
theorem data_endpoints (h : IsModel P E payload F M G J U) :
    U = (InnerEndpoints.endpoints J).toRight := by
  ext p
  rw [Finset.mem_toRight, ← h.endpoint_eq]
  simp

/-- The reducer's edge-level independence follows from the recorded
root-shadow condition; it is not an additional assumption. -/
theorem atMostOne (h : IsModel P E payload F M G J U) :
    RandomClone.AtMostOne G (U.image Sum.inr) :=
  (RootShadowEndpointBridge.shadowIndependent_iff_atMostOne G h.outer U).mp
    h.shadow_independent

/-- The actual data-only part of the full union is exactly the unchanged
inner graph, with every original edge and vertex retained. -/
theorem innerPart_union_eq (h : IsModel P E payload F M G J U) :
    innerPart (ProtectedPayloadGraph.union G J) = J := by
  apply RGraph.ext
  ext e
  rw [mem_innerPart, ProtectedPayloadGraph.mem_union_edges]
  constructor
  · rintro ⟨he, hroot⟩
    rcases he with he | he
    · obtain ⟨i, hi⟩ := h.outer e he
      have hi' : i ∈ e.toLeft := Finset.mem_toLeft.mpr hi
      rw [hroot] at hi'
      exact False.elim (Finset.notMem_empty i hi')
    · exact he
  · intro he
    refine ⟨Or.inr he, ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have him : (Sum.inl i : Roots ⊕ Data) ∈ U.image Sum.inr :=
      h.inner_edges e he (Finset.mem_toLeft.mp hi)
    simp at him

/-- The inner forbidden-pattern property is a property of the actual
union's data-only subgraph, not merely of a formal decoration. -/
theorem innerPart_homFree (h : IsModel P E payload F M G J U) :
    P.HomFree (innerPart (ProtectedPayloadGraph.union G J)) := by
  rw [h.innerPart_union_eq]
  exact h.inner_free

section Finite

variable [Fintype Roots] [Fintype Data]

/-- Copying a selected actual endpoint's outer row preserves every recorded
condition at once. Its old code supplies the permitted code at all endpoints. -/
theorem clone (h : IsModel P E payload F M G J U)
    (picked : Data) (hp : picked ∈ U) :
    IsModel P E payload F M (GuardedRootClone.graph G U picked) J U where
  endpoint_eq := h.endpoint_eq
  inner_free := h.inner_free
  outer := GuardedRootClone.graph_isOuter G h.outer U picked
  shadow_independent := fun a ha b hb hab =>
    GuardedRootClone.shadow_independent G U picked a b ha hb hab
  endpoint_compatible := fun a ha =>
    (GuardedRootCode.compatible_cloned_iff E G U picked a ha payload).mpr
      (h.endpoint_compatible picked hp)
  mixed_legal := EndpointPatternLegality.MixedLegal.clone_of_mem_endpoints
    F M G J U picked h.inner_edges (h.endpoint_mem picked hp) h.mixed_legal

/-- Both permitted outer-graph outcomes carry the same actual inner model. -/
theorem of_fixed_or_clone (h : IsModel P E payload F M G J U)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : H = G ∨ ∃ p ∈ U, H = GuardedRootClone.graph G U p) :
    IsModel P E payload F M H J U := by
  rcases hH with rfl | ⟨p, hp, rfl⟩
  · exact h
  · exact h.clone p hp

/-- Literal cloning leaves the full union's inner subgraph P-hom-free.
This is derived from the original model and the exact graph identity. -/
theorem cloned_innerPart_homFree (h : IsModel P E payload F M G J U)
    (picked : Data) (hp : picked ∈ U) :
    P.HomFree (innerPart (ProtectedPayloadGraph.union
      (GuardedRootClone.graph G U picked) J)) :=
  (h.clone picked hp).innerPart_homFree

end Finite
end IsModel

end TuranUniversality.StructuralThree.GuardedEndpointModel
