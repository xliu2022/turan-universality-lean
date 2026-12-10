module

public import TuranUniversality.StructuralThree.FunctionalPullback
public import TuranUniversality.StructuralThree.RootShadow
public import TuranUniversality.StructuralThree.RandomClonePolynomial

@[expose] public section

/-!
# A real outer-row cloning graph on the original finite vertex set

Every data point in U is assigned the row of the selected old endpoint u.
The map is root-preserving and may identify arbitrarily many data points.
For a graph G, the result is the r-uniform inverse image of G under that
map, so every new edge maps to an actual old edge.

The implication for finite positive guarded witnesses follows without any
informal assertion about a forbidden grammar: their maps compose with this
explicit graph homomorphism. The separate inner graph is never modified.
-/

namespace TuranUniversality.StructuralThree.GuardedRootClone

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Data]

/-- Collapse the chosen endpoint set, fixing every named root. -/
def collapse (U : Finset Data) (picked : Data) : Roots ⊕ Data → Roots ⊕ Data
  | Sum.inl i => Sum.inl i
  | Sum.inr a => Sum.inr (if a ∈ U then picked else a)

@[simp] theorem collapse_root (U : Finset Data) (picked : Data) (i : Roots) :
    collapse U picked (Sum.inl i) = Sum.inl i := rfl

@[simp] theorem collapse_data_mem (U : Finset Data) (picked a : Data)
    (ha : a ∈ U) : collapse (Roots := Roots) U picked (Sum.inr a) = Sum.inr picked := by
  simp [collapse, ha]

@[simp] theorem collapse_data_not_mem (U : Finset Data) (picked a : Data)
    (ha : a ∉ U) : collapse (Roots := Roots) U picked (Sum.inr a) = Sum.inr a := by
  simp [collapse, ha]

variable [Fintype Roots] [Fintype Data] [DecidableEq Roots]

/-- Every new edge is the exact pullback of one actual outer edge. -/
noncomputable def graph (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data) : RGraph (Roots ⊕ Data) 3 :=
  G.functionalPullback (collapse U picked)

@[simp] theorem mem_graph (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data) (e : Finset (Roots ⊕ Data)) :
    e ∈ (graph G U picked).edges ↔ e.card = 3 ∧
      e.image (collapse U picked) ∈ G.edges := by
  exact G.mem_functionalPullback _ e

/-- The actual vertex-collapse map is a graph homomorphism. -/
theorem graph_hom (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data) :
    (graph G U picked).IsHom G (collapse U picked) :=
  G.functionalPullback_isHom _

/-- A cloned outer graph remains an outer graph: no data-only triples appear. -/
theorem graph_isOuter (G : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (U : Finset Data) (picked : Data) :
    RootShadow.IsOuter (graph G U picked) := by
  intro e he
  have him : e.image (collapse U picked) ∈ G.edges :=
    ((mem_graph G U picked e).mp he).2
  obtain ⟨i, hi⟩ := hG _ him
  obtain ⟨v, hv, hvi⟩ := Finset.mem_image.mp hi
  cases v with
  | inl j => exact ⟨j, hv⟩
  | inr a => cases hvi

/-- Two distinct cloned endpoints never participate together in an edge. -/
theorem graph_atMostOne (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data) :
    RandomClone.AtMostOne (graph G U picked) (U.image Sum.inr) := by
  intro e he a ha haU b hb hbU
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp haU
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hbU
  have hinj := (graph_hom G U picked).injOn_edge he
  have hsame : collapse (Roots := Roots) U picked (Sum.inr a') =
      collapse U picked (Sum.inr b') := by
    simp [collapse, ha', hb']
  exact hinj ha hb hsame

/-- Root-shadow rows at cloned positions are exactly the selected old row,
when the other endpoint is outside U. -/
theorem adjacent_cloned_iff (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked a b : Data)
    (ha : a ∈ U) (hb : b ∉ U) :
    RootShadow.Adjacent (graph G U picked) a b ↔
      RootShadow.Adjacent G picked b := by
  have hab : a ≠ b := by
    intro h
    exact hb (h ▸ ha)
  constructor
  · rintro ⟨i, hi⟩
    have him := ((mem_graph G U picked _).mp hi).2
    refine ⟨i, ?_⟩
    simpa [collapse, ha, hb] using him
  · rintro ⟨i, hi⟩
    refine ⟨i, (mem_graph G U picked _).mpr ⟨?_, ?_⟩⟩
    · simp [hab]
    · simpa [collapse, ha, hb] using hi

/-- Internal pairs of cloned endpoints have no root-shadow edge. -/
theorem shadow_independent (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data)
    (a b : Data) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ¬ RootShadow.Adjacent (graph G U picked) a b := by
  rintro ⟨i, hi⟩
  have h := graph_atMostOne G U picked _ hi (Sum.inr a)
    (by simp) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    (Sum.inr b) (by simp) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  exact hab (Sum.inr.inj h)

/-- The homomorphic-image forbidden basis remains free after row cloning. -/
theorem familyFree_cloned (F : Finset (FiniteGraph 3))
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (hfree : familyFree (homomorphicClosure F) G) :
    familyFree (homomorphicClosure F) (graph G U picked) := by
  exact RGraph.familyFree_homomorphicClosure_functionalPullback F G _ hfree

end TuranUniversality.StructuralThree.GuardedRootClone
