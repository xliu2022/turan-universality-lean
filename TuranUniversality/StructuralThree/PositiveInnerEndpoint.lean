module

public import TuranUniversality.StructuralThree.GuardedRootClone
public import TuranUniversality.StructuralThree.PositivePatternLegality
public import TuranUniversality.StructuralThree.GuardedOneEndpoint

@[expose] public section

/-!
# Positive private inner-edge certificates

Here positivity refers to vertex weights. This is an auxiliary weighted
witness predicate; the manuscript's positive forbidden patterns only
specify present edges and do not require positive vertex weights.

An outer forbidden core may have one distinguished position which is
certified to be an inner endpoint by an additional inner edge.  The two
other vertices of this inner edge are PRIVATE partners, not guarded
outer-core positions.  Therefore the outer-row collapsing homomorphism
cannot simply map these private partners to the selected endpoint.
Instead one must rechoose an actual old positive inner edge through the
selected endpoint.  This is precisely what the cloned-endpoint theorem
below establishes.

The selected point must be a *positive* inner endpoint.  A positive
coordinate incident only with zero-weight inner edges is insufficient.
-/

namespace TuranUniversality.StructuralThree

universe u v w
variable {V : Type u} {C : Type v} {Roots : Type u} {Data : Type w}
  [DecidableEq V] [DecidableEq C]
  [Fintype Roots] [Fintype Data] [DecidableEq Roots] [DecidableEq Data]

/-- A genuine inner edge through `v`, all of whose private partners also
have strictly positive weight. -/
def HasPositiveInnerEdge (J : RGraph V 3) (x : V → ℝ) (v : V) : Prop :=
  ∃ e ∈ J.edges, v ∈ e ∧ ∀ w ∈ e, 0 < x w

theorem HasPositiveInnerEdge.vertex_positive
    {J : RGraph V 3} {x : V → ℝ} {v : V}
    (h : HasPositiveInnerEdge J x v) : 0 < x v := by
  obtain ⟨e, _, hv, he⟩ := h
  exact he v hv

theorem HasPositiveInnerEdge.of_support_subset
    {J : RGraph V 3} {x y : V → ℝ} {v : V}
    (hxy : ∀ w, 0 < y w → 0 < x w)
    (h : HasPositiveInnerEdge J y v) : HasPositiveInnerEdge J x v := by
  obtain ⟨e, he, hv, hpos⟩ := h
  exact ⟨e, he, hv, fun w hw => hxy w (hpos w hw)⟩

/-- The core is a positive outer homomorphism, while an inner edge with
private partners certifies its one marked endpoint. -/
def PositiveEndpointWitness (P : RGraph C 3) (marked : C)
    (G J : RGraph V 3) (x : V → ℝ) : Prop :=
  ∃ f : C → V, P.IsHom G f ∧ (∀ c : C, 0 < x (f c)) ∧
    HasPositiveInnerEdge J x (f marked)

def PositiveEndpointFree (P : RGraph C 3) (marked : C)
    (G J : RGraph V 3) (x : V → ℝ) : Prop :=
  ¬ PositiveEndpointWitness P marked G J x

/-- Removing positive mass cannot create a new outer/inner mixed witness.
The inner graph itself remains the same, including its private partners. -/
theorem PositiveEndpointFree.of_support_subset
    (P : RGraph C 3) (marked : C) (G J : RGraph V 3)
    (x y : V → ℝ) (hxy : ∀ v, 0 < y v → 0 < x v)
    (hfree : PositiveEndpointFree P marked G J x) :
    PositiveEndpointFree P marked G J y := by
  rintro ⟨f, hf, hpos, hinner⟩
  apply hfree
  exact ⟨f, hf, fun c => hxy (f c) (hpos c),
    HasPositiveInnerEdge.of_support_subset hxy hinner⟩

namespace GuardedRootClone

omit [Fintype Roots] [Fintype Data] [DecidableEq Roots] in
/-- All core positions keep positive mass under the collapse, provided
its chosen endpoint already has positive mass. -/
theorem collapse_positive (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (picked : Data)
    (hpicked : 0 < x (Sum.inr picked)) (v : Roots ⊕ Data)
    (hv : 0 < x v) : 0 < x (collapse U picked v) := by
  cases v with
  | inl i => simpa [collapse] using hv
  | inr a =>
      by_cases ha : a ∈ U
      · simpa [collapse, ha] using hpicked
      · simpa [collapse, ha] using hv

end GuardedRootClone

/-- A mixed positive pattern with one marked inner endpoint remains absent
after outer-row cloning.  An old edge through `picked` supplies NEW private
partner witnesses; collapsing those partners would be incorrect.

The hypothesis on J says that all inner edges live in U, and the positive
endpoint premise requires a genuine inner edge through the chosen carrier.
No condition on the number or identities of the private partners is needed. -/
theorem PositiveEndpointFree.clone
    (P : RGraph C 3) (marked : C)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hpicked : HasPositiveInnerEdge J x (Sum.inr picked))
    (hfree : PositiveEndpointFree P marked G J x) :
    PositiveEndpointFree P marked (GuardedRootClone.graph G U picked) J x := by
  rintro ⟨f, hf, hpos, hinner⟩
  obtain ⟨e, he, hfme, _⟩ := hinner
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (hJ e he hfme)
  have hpoint : GuardedRootClone.collapse U picked (f marked) = Sum.inr picked := by
    rw [← hfa]
    exact GuardedRootClone.collapse_data_mem U picked a ha
  have hpositive : 0 < x (Sum.inr picked) := hpicked.vertex_positive
  have hpos' (c : C) : 0 < x (GuardedRootClone.collapse U picked (f c)) :=
    GuardedRootClone.collapse_positive x U picked hpositive (f c) (hpos c)
  apply hfree
  refine ⟨GuardedRootClone.collapse U picked ∘ f,
    (GuardedRootClone.graph_hom G U picked).comp hf, hpos', ?_⟩
  change HasPositiveInnerEdge J x
    (GuardedRootClone.collapse U picked (f marked))
  rw [hpoint]
  exact hpicked

end TuranUniversality.StructuralThree
