module

public import TuranUniversality.Hypergraph.Basic
public import Mathlib.Data.Finset.Union

/-!
# Incident-edge support with the exact multiplicative vertex bound

For witness vertices in a designated data set, replace each vertex by an
incident edge containing it; keep the other witness vertices.  The resulting
finite support contains every original witness vertex and has at most
`r * X.card` vertices.  Counting a data witness both individually and inside
its incident edge would give an unnecessarily larger bound; the construction
below avoids that duplication explicitly.
-/

@[expose] public section

namespace TuranUniversality.StructuralSuspension

variable {V : Type*} [DecidableEq V]

/-- Keep nondata witnesses and adjoin one chosen edge per data witness. -/
def incidentSupport (X D : Finset V) (E : V → Finset V) : Finset V :=
  (X \ D) ∪ (X ∩ D).biUnion E

theorem subset_incidentSupport (X D : Finset V) (E : V → Finset V)
    (hself : ∀ x ∈ X ∩ D, x ∈ E x) : X ⊆ incidentSupport X D E := by
  intro x hx
  by_cases hxD : x ∈ D
  · exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxD⟩,
        hself x (Finset.mem_inter.mpr ⟨hx, hxD⟩)⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)

theorem edge_subset_incidentSupport (X D : Finset V) (E : V → Finset V)
    {x : V} (hx : x ∈ X ∩ D) : E x ⊆ incidentSupport X D E := by
  intro v hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)

/-- The data witnesses are already included in their chosen edges.  The
correct bound is `r * X.card`, with no extra copy of `X.card`. -/
theorem incidentSupport_card_le (X D : Finset V) (E : V → Finset V)
    (r : ℕ) (hr : 1 ≤ r) (hcard : ∀ x ∈ X ∩ D, (E x).card ≤ r) :
    (incidentSupport X D E).card ≤ r * X.card := by
  have hkeep : (X \ D).card ≤ r * (X \ D).card := by
    simpa only [one_mul] using Nat.mul_le_mul_right (X \ D).card hr
  calc
    (incidentSupport X D E).card ≤ (X \ D).card + ((X ∩ D).biUnion E).card :=
      Finset.card_union_le _ _
    _ ≤ (X \ D).card + (X ∩ D).card * r :=
      Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ r hcard) _
    _ ≤ r * (X \ D).card + r * (X ∩ D).card :=
      Nat.add_le_add hkeep (Nat.le_of_eq (Nat.mul_comm _ _))
    _ = r * ((X \ D).card + (X ∩ D).card) := (Nat.mul_add _ _ _).symm
    _ = r * X.card := by rw [Finset.card_sdiff_add_card_inter]

/-- Choose actual incident edges and obtain a finite support containing
all witnesses and those edges, with the exact `r * |X|` bound. -/
theorem exists_incidentSupport {r : ℕ} (G : RGraph V r) (X D : Finset V)
    (hr : 1 ≤ r) (hincident : ∀ x ∈ X ∩ D, ∃ e ∈ G.edges, x ∈ e) :
    ∃ Y : Finset V, X ⊆ Y ∧ Y.card ≤ r * X.card ∧
      ∀ x ∈ X ∩ D, ∃ e ∈ G.edges, x ∈ e ∧ e ⊆ Y := by
  classical
  let E : V → Finset V := fun x =>
    if hx : x ∈ X ∩ D then (hincident x hx).choose else ∅
  have hE : ∀ x ∈ X ∩ D, E x ∈ G.edges ∧ x ∈ E x := by
    intro x hx
    simpa only [E, dite_eq_left hx] using (hincident x hx).choose_spec
  refine ⟨incidentSupport X D E, subset_incidentSupport X D E
    (fun x hx => (hE x hx).2), ?_, ?_⟩
  · exact incidentSupport_card_le X D E r hr
      (fun x hx => (G.uniform (E x) (hE x hx).1).le)
  · intro x hx
    exact ⟨E x, (hE x hx).1, (hE x hx).2, edge_subset_incidentSupport X D E hx⟩

end TuranUniversality.StructuralSuspension
