module

public import TuranUniversality.Weighted.Model

@[expose] public section

/-! # Actual root shadows and outer graphs

For an outer three-graph, two data vertices occur together in an edge
exactly when a root witnesses their adjacency. This connects the finite
merging criterion to the manuscript's Boolean root shadow.
-/

namespace TuranUniversality.StructuralThree.RootShadow

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]

def IsOuter (G : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ e ∈ G.edges, ∃ i : Roots, Sum.inl i ∈ e

def Adjacent (G : RGraph (Roots ⊕ Data) 3) (a b : Data) : Prop :=
  ∃ i : Roots, {Sum.inl i, Sum.inr a, Sum.inr b} ∈ G.edges

/-- Discard only inner edges, preserving the actual outer edge set. -/
def outerGraph (G : RGraph (Roots ⊕ Data) 3) : RGraph (Roots ⊕ Data) 3 where
  edges := G.edges.filter fun e => e.toLeft.Nonempty
  uniform e he := G.uniform e (Finset.mem_filter.mp he).1

theorem outerGraph_isOuter (G : RGraph (Roots ⊕ Data) 3) : IsOuter (outerGraph G) := by
  intro e he
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp he).2
  exact ⟨i, Finset.mem_toLeft.mp hi⟩

theorem outerGraph_edges_subset (G : RGraph (Roots ⊕ Data) 3) :
    (outerGraph G).edges ⊆ G.edges := Finset.filter_subset _ _

theorem adjacent_symm (G : RGraph (Roots ⊕ Data) 3) {a b : Data}
    (h : Adjacent G a b) : Adjacent G b a := by
  obtain ⟨i, hi⟩ := h
  have heq : ({Sum.inl i, Sum.inr b, Sum.inr a} : Finset (Roots ⊕ Data)) =
      {Sum.inl i, Sum.inr a, Sum.inr b} := by ext; simp; tauto
  exact ⟨i, heq.symm ▸ hi⟩

theorem adjacent_irrefl (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    ¬ Adjacent G a a := by
  rintro ⟨i, hi⟩
  have hc := G.uniform _ hi
  simp at hc

theorem adjacent_iff_pair_covered (G : RGraph (Roots ⊕ Data) 3)
    (hG : IsOuter G) {a b : Data} (hab : a ≠ b) :
    Adjacent G a b ↔
      ∃ e ∈ G.edges, Sum.inr a ∈ e ∧ Sum.inr b ∈ e := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi, by simp, by simp⟩
  · rintro ⟨e, he, ha, hb⟩
    obtain ⟨i, hi⟩ := hG e he
    have hsub : ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ⊆ e := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard : ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)).card = 3 := by
      simp [hab]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [G.uniform e he, hcard])
    exact ⟨i, heq.symm ▸ he⟩

theorem adjacent_outerGraph_iff (G : RGraph (Roots ⊕ Data) 3) (a b : Data) :
    Adjacent (outerGraph G) a b ↔ Adjacent G a b := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).1⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    exact ⟨i, Finset.mem_toLeft.mpr (by simp)⟩

end TuranUniversality.StructuralThree.RootShadow
