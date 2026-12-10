module

public import TuranUniversality.StructuralThree.GuardedRootClone

@[expose] public section

/-!
# Preservation of actual two-root codes during row cloning

A type code is defined by positive root-root-data edges, not by an
externally assigned type label.  When all vertices of U receive the row of
picked, each resulting two-root incidence at an endpoint of U is precisely
the corresponding old incidence at picked.
-/

namespace TuranUniversality.StructuralThree.GuardedRootCode

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [Fintype Roots] [Fintype Data] [DecidableEq Roots] [DecidableEq Data]

/-- Literal transfer of the two-root edge, including the simplicity check. -/
theorem twoRoot_edge_iff (G : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked a : Data) (ha : a ∈ U)
    (i j : Roots) (hij : i ≠ j) :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈
        (GuardedRootClone.graph G U picked).edges ↔
    ({Sum.inl i, Sum.inl j, Sum.inr picked} : Finset (Roots ⊕ Data)) ∈
        G.edges := by
  rw [GuardedRootClone.mem_graph]
  have hc : ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)).card = 3 := by
    simp [hij]
  simp only [hc, true_and]
  simp [GuardedRootClone.collapse, ha]

/-- A candidate type is one which allows every two-root pair actually
incident with the data point. -/
def CodeCompatible (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) (k : Kind) : Prop :=
  ∀ i j : Roots, i ≠ j →
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges →
    ({i, j} : Finset Roots) ∈ E k

/-- Row cloning preserves the *entire* candidate set of the chosen row,
not merely one designated or declared type. -/
theorem compatible_cloned_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (picked a : Data) (ha : a ∈ U) (k : Kind) :
    CodeCompatible E (GuardedRootClone.graph G U picked) a k ↔
      CodeCompatible E G picked k := by
  constructor
  · intro h i j hij he
    exact h i j hij ((twoRoot_edge_iff G U picked a ha i j hij).2 he)
  · intro h i j hij he
    exact h i j hij ((twoRoot_edge_iff G U picked a ha i j hij).1 he)

/-- The actual finite candidate set, with ambiguous types retained. -/
noncomputable def candidates [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) : Finset Kind := by
  classical
  exact Finset.univ.filter (CodeCompatible E G a)

/-- Every copied endpoint has exactly the candidate set of the selected old
row. In particular, ambiguity is preserved when the selected row is ambiguous.
The candidate set need not agree with the endpoint's own pre-cloning code. -/
theorem candidateSets_cloned [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (picked a : Data) (ha : a ∈ U) :
    candidates E (GuardedRootClone.graph G U picked) a =
      candidates E G picked := by
  classical
  ext k
  simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact compatible_cloned_iff E G U picked a ha k

end TuranUniversality.StructuralThree.GuardedRootCode
