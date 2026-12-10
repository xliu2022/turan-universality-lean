module

public import TuranUniversality.StructuralThree.RootedGraphPatterns
public import TuranUniversality.StructuralThree.RootedPatternFamilies
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Computable numbering of the actual rooted compiler output

The existing private-partner construction has a data carrier depending on
its marked endpoints. Sorting those endpoints gives a computable bijection
with a finite ordinal. Relabelling the actual union graph along that
bijection produces the general finite rooted graph catalogue, with exactly
the same vertices and witnesses, including when the data carrier is empty.

Only the source carrier is renumbered. Named roots remain fixed and data
vertices still map to data; no root-elimination claim is made.
-/

namespace TuranUniversality.StructuralThree.RootedPatternFlattening

universe u v
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

section OnePattern

variable {n : ℕ} (P : RootedPositivePatterns.Pattern Roots (Fin n))

def slots : ℕ := n + 2 * P.endpoints.card

/-- The increasing endpoint enumeration and the usual sum/product
equivalences are all computable; no arbitrary finite-carrier choice is used. -/
def slotEquiv : P.DataSlots ≃ Fin (slots P) :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
    ((Equiv.prodCongr (P.endpoints.orderIsoOfFin rfl).toEquiv.symm
      finTwoEquiv.symm).trans finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by simp [slots, Nat.mul_comm])))

def vertexEquiv : Roots ⊕ P.DataSlots ≃ Roots ⊕ Fin (slots P) :=
  Equiv.sumCongr (Equiv.refl Roots) (slotEquiv P)

/-- An actual three-graph on the numbered data carrier. -/
def graph : RGraph (Roots ⊕ Fin (slots P)) 3 where
  edges := P.unionGraph.edges.image (fun e => e.image (vertexEquiv P))
  uniform e he := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ (vertexEquiv P).injective]
    exact P.unionGraph.uniform d hd

theorem graph_hom_iff (H : RGraph (Roots ⊕ Data) 3) (f : Fin (slots P) → Data) :
    (graph P).IsHom H (Sum.map id f) ↔
      P.unionGraph.IsHom H (P.rootedMap (f ∘ slotEquiv P)) := by
  have hmap : Sum.map id f ∘ vertexEquiv P = P.rootedMap (f ∘ slotEquiv P) := by
    funext v
    cases v <;> rfl
  constructor
  · intro h e he
    have hm := h (e.image (vertexEquiv P)) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    simpa only [Finset.image_image, hmap] using hm
  · intro h e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    simpa only [Finset.image_image, hmap] using h d hd

/-- Exact witness transport into every target graph, with no nonempty-data
assumption and no padding vertices. -/
theorem realizes_graph_iff (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Realizes (RootedGraphPatterns.pack (graph P)) H ↔
      ∃ f : P.DataSlots → Data, P.unionGraph.IsHom H (P.rootedMap f) := by
  rw [RootedGraphPatterns.realizes_pack]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ slotEquiv P, (graph_hom_iff P H f).mp hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ (slotEquiv P).symm, (graph_hom_iff P H _).mpr ?_⟩
    have hcomp : (f ∘ (slotEquiv P).symm) ∘ slotEquiv P = f := by
      funext a
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hcomp]
    exact hf

theorem slots_le : slots P ≤ 3 * n := by
  have hc : P.endpoints.card ≤ n := by
    simpa using Finset.card_le_univ P.endpoints
  dsimp [slots]
  omega

end OnePattern

/-- Computably turn any existing compiler output into the arbitrary rooted
three-graph interface, preserving its exact number of vertices. -/
def flatten (A : RootedPatternFamilies.Packed Roots) : RootedGraphPatterns.Packed Roots :=
  RootedGraphPatterns.pack (graph A.2)

@[simp] theorem flatten_fst (A : RootedPatternFamilies.Packed Roots) :
    (flatten A).1 = A.1 + 2 * A.2.endpoints.card := rfl

theorem realizes_flatten_iff (A : RootedPatternFamilies.Packed Roots)
    (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Realizes (flatten A) H ↔
      ∃ f : A.2.DataSlots → Data, A.2.unionGraph.IsHom H (A.2.rootedMap f) :=
  realizes_graph_iff A.2 H

theorem realizes_flatten_union_iff (A : RootedPatternFamilies.Packed Roots)
    (G J : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Realizes (flatten A) (ProtectedPayloadGraph.union G J) ↔
      A.2.UnionRealizes G J :=
  realizes_flatten_iff A (ProtectedPayloadGraph.union G J)

def flattenFamily (F : Finset (RootedPatternFamilies.Packed Roots)) :
    Finset (RootedGraphPatterns.Packed Roots) := F.image flatten

@[simp] theorem mem_flattenFamily (F : Finset (RootedPatternFamilies.Packed Roots))
    (A : RootedGraphPatterns.Packed Roots) :
    A ∈ flattenFamily F ↔ ∃ P ∈ F, flatten P = A := Finset.mem_image

/-- Conversion of a finite catalogue preserves the existing single-union
semantics exactly, without outer/data-only shape assumptions. -/
theorem free_flattenFamily_iff_unionFree (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Free (flattenFamily F) (ProtectedPayloadGraph.union G J) ↔
      RootedPatternFamilies.UnionFree F G J := by
  constructor
  · intro h P hP hreal
    exact h (flatten P) (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
      ((realizes_flatten_union_iff P G J).mpr hreal)
  · intro h A hA hreal
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
    exact h P hP ((realizes_flatten_union_iff P G J).mp hreal)

/-- Where the old two-role semantics is exact, the generic actual graph
catalogue has the same forbidden-pattern meaning. -/
theorem free_flattenFamily_iff_free (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3)
    (hF : ∀ P ∈ F, RootShadow.IsOuter P.2.outer)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J) :
    RootedGraphPatterns.Free (flattenFamily F) (ProtectedPayloadGraph.union G J) ↔
      RootedPatternFamilies.Free F G J :=
  (free_flattenFamily_iff_unionFree F G J).trans
    (RootedPatternFamilies.unionFree_iff_free F G J hF hG hJ)

@[simp] theorem flattenFamily_empty :
    flattenFamily (∅ : Finset (RootedPatternFamilies.Packed Roots)) = ∅ := by
  simp [flattenFamily]

theorem flattenFamily_union (F K : Finset (RootedPatternFamilies.Packed Roots)) :
    flattenFamily (F ∪ K) = flattenFamily F ∪ flattenFamily K := by
  simp [flattenFamily, Finset.image_union]

theorem card_flattenFamily_le (F : Finset (RootedPatternFamilies.Packed Roots)) :
    (flattenFamily F).card ≤ F.card := Finset.card_image_le

variable [Fintype Roots]

/-- Finite ordinal numbering preserves the exact old carrier order. -/
theorem order_flatten (A : RootedPatternFamilies.Packed Roots) :
    RootedGraphPatterns.order (flatten A) = RootedPatternFamilies.order A := by
  simp only [RootedGraphPatterns.order, flatten_fst, RootedPatternFamilies.order]
  omega

theorem order_flatten_le (A : RootedPatternFamilies.Packed Roots) :
    RootedGraphPatterns.order (flatten A) ≤ Fintype.card Roots + 3 * A.1 := by
  exact Nat.add_le_add_left (slots_le A.2) _

theorem order_mem_flattenFamily_le (F : Finset (RootedPatternFamilies.Packed Roots))
    (B : ℕ) (hF : ∀ P ∈ F, RootedPatternFamilies.order P ≤ B)
    {A : RootedGraphPatterns.Packed Roots} (hA : A ∈ flattenFamily F) :
    RootedGraphPatterns.order A ≤ B := by
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
  rw [order_flatten]
  exact hF P hP

end TuranUniversality.StructuralThree.RootedPatternFlattening
