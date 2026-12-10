module

public import TuranUniversality.StructuralThree.RootedPositivePatterns
public import TuranUniversality.StructuralThree.RootedPatternUnion

@[expose] public section

/-! # Finite rooted pattern families with varying core sizes

The natural-number tag records the actual core carrier of each member.
This permits finite unions of compiled rules of different orders without
padding their data carriers or assuming a default data vertex.
-/

namespace TuranUniversality.StructuralThree.RootedPatternFamilies

universe u v
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

abbrev Packed (Roots : Type u) [DecidableEq Roots] :=
  Σ n : ℕ, RootedPositivePatterns.Pattern Roots (Fin n)

def pack {n : ℕ} (P : RootedPositivePatterns.Pattern Roots (Fin n)) : Packed Roots := ⟨n, P⟩

def Realizes (P : Packed Roots) (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  P.2.Realizes G J

@[simp] theorem realizes_pack {n : ℕ}
    (P : RootedPositivePatterns.Pattern Roots (Fin n)) (G J : RGraph (Roots ⊕ Data) 3) :
    Realizes (pack P) G J ↔ P.Realizes G J := Iff.rfl

def Free (F : Finset (Packed Roots)) (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ P ∈ F, ¬ Realizes P G J

theorem free_union (F K : Finset (Packed Roots)) (G J : RGraph (Roots ⊕ Data) 3) :
    Free (F ∪ K) G J ↔ Free F G J ∧ Free K G J := by
  simp only [Free, Finset.forall_mem_union]

/-- Each test now uses one actual source three-graph; the roots and the
data sort remain distinguished in its allowed homomorphisms. -/
def UnionFree (F : Finset (Packed Roots)) (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ P ∈ F, ¬ P.2.UnionRealizes G J

theorem unionFree_iff_free (F : Finset (Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3)
    (hF : ∀ P ∈ F, RootShadow.IsOuter P.2.outer)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J) :
    UnionFree F G J ↔ Free F G J := by
  constructor
  · intro h P hP hreal
    exact h P hP ((P.2.union_realizes_iff G J (hF P hP) hG hJ).mpr hreal)
  · intro h P hP hreal
    exact h P hP ((P.2.union_realizes_iff G J (hF P hP) hG hJ).mp hreal)

/-- These are genuine positive finite graph tests, regardless of code legality. -/
theorem free_of_subgraph (F : Finset (Packed Roots)) (G J H K : RGraph (Roots ⊕ Data) 3)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges) (hfree : Free F H K) :
    Free F G J := by
  intro P hP hreal
  exact hfree P hP (RootedPositivePatterns.Pattern.Realizes.mono P.2 hG hJ hreal)

variable [Fintype Roots]

def order (P : Packed Roots) : ℕ := Fintype.card Roots + P.1 + 2 * P.2.endpoints.card

/-- The recorded order is exactly the carrier size of the actual expanded graphs. -/
theorem order_eq_vertex_card (P : Packed Roots) :
    order P = Fintype.card (Roots ⊕ P.2.DataSlots) := by
  rw [RootedPositivePatterns.Pattern.vertex_card]
  simp only [order, Fintype.card_fin]

@[simp] theorem order_pack {n : ℕ}
    (P : RootedPositivePatterns.Pattern Roots (Fin n)) :
    order (pack P) = Fintype.card Roots + n + 2 * P.endpoints.card := rfl

end TuranUniversality.StructuralThree.RootedPatternFamilies
