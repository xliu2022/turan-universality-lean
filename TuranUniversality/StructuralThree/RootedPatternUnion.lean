module

public import TuranUniversality.StructuralThree.RootedPositivePatterns
public import TuranUniversality.StructuralThree.ProtectedPayloadGraph

@[expose] public section

/-! # Removing the two edge roles while retaining named roots

For outer graphs, every edge contains a root. Inner graphs have data-only
edges. A root-fixing and data-sorted map therefore cannot confuse the two
edge roles in their union. The concrete private-partner pattern can be
tested as one ordinary three-graph, with the roots still distinguished.
This does not remove root labels or assert unrestricted unlabelled homs.
-/

namespace TuranUniversality.StructuralThree.RootedPositivePatterns.Pattern

universe u v w
variable {Roots : Type u} {Core : Type v} {Data : Type w}
  [DecidableEq Roots] [DecidableEq Core] [DecidableEq Data]
  (P : RootedPositivePatterns.Pattern Roots Core)

theorem outerGraph_isOuter (hP : RootShadow.IsOuter P.outer) :
    RootShadow.IsOuter P.outerGraph := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i, hi⟩ := hP d hd
  exact ⟨i, Finset.mem_image.mpr ⟨Sum.inl i, hi, rfl⟩⟩

theorem innerGraph_dataOnly : RootedPositivePatterns.DataOnly P.innerGraph := by
  intro e he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  ext i
  simp [privateEdge]

/-- A named-root-preserving data map preserves exactly the roots in an edge. -/
theorem toLeft_image_rootedMap (f : P.DataSlots → Data)
    (e : Finset (Roots ⊕ P.DataSlots)) :
    (e.image (P.rootedMap f)).toLeft = e.toLeft := by
  ext i
  simp only [Finset.mem_toLeft, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, heq⟩
    cases v with
    | inl j =>
        have hji : j = i := by simpa [rootedMap] using heq
        simpa [hji] using hv
    | inr a => simp [rootedMap] at heq
  · intro hi
    exact ⟨Sum.inl i, hi, rfl⟩

/-- One concrete ordinary three-graph on roots, core and private partners. -/
def unionGraph : RGraph (Roots ⊕ P.DataSlots) 3 :=
  ProtectedPayloadGraph.union P.outerGraph P.innerGraph

/-- Rooted homomorphisms into the actual union recover the edge roles
automatically from the presence or absence of a root in each edge. -/
theorem hom_union_iff (G J : RGraph (Roots ⊕ Data) 3)
    (hP : RootShadow.IsOuter P.outer) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) (f : P.DataSlots → Data) :
    P.unionGraph.IsHom (ProtectedPayloadGraph.union G J) (P.rootedMap f) ↔
      P.outerGraph.IsHom G (P.rootedMap f) ∧ P.innerGraph.IsHom J (P.rootedMap f) := by
  constructor
  · intro h
    constructor
    · intro e he
      have ht := h e ((ProtectedPayloadGraph.mem_union_edges _ _ _).mpr (Or.inl he))
      rw [ProtectedPayloadGraph.mem_union_edges] at ht
      rcases ht with ht | ht
      · exact ht
      · obtain ⟨i, hi⟩ := P.outerGraph_isOuter hP e he
        have him : Sum.inl i ∈ e.image (P.rootedMap f) :=
          Finset.mem_image.mpr ⟨Sum.inl i, hi, rfl⟩
        have hil := Finset.mem_toLeft.mpr him
        rw [hJ _ ht] at hil
        exact False.elim (Finset.notMem_empty i hil)
    · intro e he
      have ht := h e ((ProtectedPayloadGraph.mem_union_edges _ _ _).mpr (Or.inr he))
      rw [ProtectedPayloadGraph.mem_union_edges] at ht
      rcases ht with ht | ht
      · obtain ⟨i, hi⟩ := hG _ ht
        have hil := Finset.mem_toLeft.mpr hi
        rw [P.toLeft_image_rootedMap f e, P.innerGraph_dataOnly e he] at hil
        exact False.elim (Finset.notMem_empty i hil)
      · exact ht
  · rintro ⟨ho, hi⟩ e he
    change e ∈ (ProtectedPayloadGraph.union P.outerGraph P.innerGraph).edges at he
    rw [ProtectedPayloadGraph.mem_union_edges] at he ⊢
    exact he.elim (fun h => Or.inl (ho e h)) (fun h => Or.inr (hi e h))

/-- The roots remain fixed and the private data slots remain data-sorted. -/
def UnionRealizes (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∃ f : P.DataSlots → Data,
    P.unionGraph.IsHom (ProtectedPayloadGraph.union G J) (P.rootedMap f)

theorem union_realizes_iff (G J : RGraph (Roots ⊕ Data) 3)
    (hP : RootShadow.IsOuter P.outer) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    P.UnionRealizes G J ↔ P.Realizes G J := by
  simp only [UnionRealizes, Realizes, P.hom_union_iff G J hP hG hJ]

/-- The single ordinary source graph has the exact original endpoint
certificate semantics in an outer/data-only target presentation. -/
theorem union_realizes_iff_endpoints (G J : RGraph (Roots ⊕ Data) 3)
    (hP : RootShadow.IsOuter P.outer) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    P.UnionRealizes G J ↔
      ∃ f : Core → Data, P.outer.IsHom G (Sum.map id f) ∧
        ∀ a ∈ P.endpoints, EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a)) :=
  (P.union_realizes_iff G J hP hG hJ).trans (P.realizes_iff G J hJ)

end TuranUniversality.StructuralThree.RootedPositivePatterns.Pattern
