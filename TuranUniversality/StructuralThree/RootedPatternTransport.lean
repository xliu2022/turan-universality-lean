module

public import TuranUniversality.StructuralThree.RootedPatternFamilies
public import TuranUniversality.StructuralThree.FunctionalPullback

@[expose] public section

/-! # Data-map transport and vertex deletion for rooted pattern families

Witnesses compose with any data map whose root-fixing extension preserves
the relevant actual edges. Consequently avoidance pulls back along those
maps, including finite functional pullbacks and restrictions to any finite
set of data vertices. No injectivity or inhabited carrier is required.

The named roots remain fixed and data remains data. These are transport
results for the rooted compiler, not a root-elimination theorem.
-/

namespace TuranUniversality.StructuralThree.RootedPatternTransport

universe u v w t
variable {Roots : Type u} {Core : Type v} {Data : Type w} {Data' : Type t}
  [DecidableEq Roots] [DecidableEq Core] [DecidableEq Data] [DecidableEq Data']

/-- Composing a rooted witness with an actual outer/inner homomorphism
preserves its two edge roles without any global injectivity requirement. -/
theorem realizes_map_data (P : RootedPositivePatterns.Pattern Roots Core)
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data')
    (hG : G.IsHom H (Sum.map id g)) (hJ : J.IsHom K (Sum.map id g))
    (h : P.Realizes G J) : P.Realizes H K := by
  obtain ⟨f, ho, hi⟩ := h
  have hmap : Sum.map id g ∘ P.rootedMap f = P.rootedMap (g ∘ f) := by
    funext v
    cases v <;> rfl
  refine ⟨g ∘ f, ?_, ?_⟩
  · rw [← hmap]
    exact hG.comp ho
  · rw [← hmap]
    exact hJ.comp hi

/-- The same composition works directly for the single actual union graph. -/
theorem unionRealizes_map_data (P : RootedPositivePatterns.Pattern Roots Core)
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data')
    (hmap : (ProtectedPayloadGraph.union G J).IsHom
      (ProtectedPayloadGraph.union H K) (Sum.map id g))
    (h : P.UnionRealizes G J) : P.UnionRealizes H K := by
  obtain ⟨f, hf⟩ := h
  have heq : Sum.map id g ∘ P.rootedMap f = P.rootedMap (g ∘ f) := by
    funext v
    cases v <;> rfl
  refine ⟨g ∘ f, ?_⟩
  rw [← heq]
  exact hmap.comp hf

/-- Separate homomorphisms of the outer and inner edges induce one actual
homomorphism of their union, without shape assumptions. -/
theorem union_hom_of_homs (G J : RGraph (Roots ⊕ Data) 3)
    (H K : RGraph (Roots ⊕ Data') 3) (g : Data → Data')
    (hG : G.IsHom H (Sum.map id g)) (hJ : J.IsHom K (Sum.map id g)) :
    (ProtectedPayloadGraph.union G J).IsHom
      (ProtectedPayloadGraph.union H K) (Sum.map id g) := by
  intro e he
  rw [ProtectedPayloadGraph.mem_union_edges] at he ⊢
  exact he.elim (fun h => Or.inl (hG e h)) (fun h => Or.inr (hJ e h))

/-- Every concrete packed forbidden witness transports, so its absence
pulls back along a root-fixing homomorphism of the two actual graphs. -/
theorem free_of_homs (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data')
    (hG : G.IsHom H (Sum.map id g)) (hJ : J.IsHom K (Sum.map id g))
    (hfree : RootedPatternFamilies.Free F H K) : RootedPatternFamilies.Free F G J := by
  intro P hP hreal
  exact hfree P hP (realizes_map_data P.2 G J H K g hG hJ hreal)

/-- Single-union rooted forbidden tests pull back under the corresponding
single-union homomorphism; no edge-role separation hypothesis is needed. -/
theorem unionFree_of_hom (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data')
    (hmap : (ProtectedPayloadGraph.union G J).IsHom
      (ProtectedPayloadGraph.union H K) (Sum.map id g))
    (hfree : RootedPatternFamilies.UnionFree F H K) :
    RootedPatternFamilies.UnionFree F G J := by
  intro P hP hreal
  exact hfree P hP (unionRealizes_map_data P.2 G J H K g hmap hreal)

theorem unionFree_of_homs (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data')
    (hG : G.IsHom H (Sum.map id g)) (hJ : J.IsHom K (Sum.map id g))
    (hfree : RootedPatternFamilies.UnionFree F H K) :
    RootedPatternFamilies.UnionFree F G J :=
  unionFree_of_hom F G J H K g (union_hom_of_homs G J H K g hG hJ) hfree

/-- Mutually homomorphic presentations have exactly the same rooted
forbidden witnesses. Data renamings are included as a special case. -/
theorem free_iff_of_homs (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (H K : RGraph (Roots ⊕ Data') 3)
    (g : Data → Data') (h : Data' → Data)
    (hG : G.IsHom H (Sum.map id g)) (hJ : J.IsHom K (Sum.map id g))
    (hH : H.IsHom G (Sum.map id h)) (hK : K.IsHom J (Sum.map id h)) :
    RootedPatternFamilies.Free F G J ↔ RootedPatternFamilies.Free F H K :=
  ⟨free_of_homs F H K G J h hH hK, free_of_homs F G J H K g hG hJ⟩

section FinitePullback

variable [Fintype Roots] [Fintype Data']

/-- Copying or restricting data along any finite-source map preserves
avoidance of the compiled rooted family. The map may identify vertices. -/
theorem free_functionalPullback (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (g : Data' → Data)
    (hfree : RootedPatternFamilies.Free F G J) :
    RootedPatternFamilies.Free F
      (G.functionalPullback (Sum.map id g)) (J.functionalPullback (Sum.map id g)) :=
  free_of_homs F _ _ G J g
    (G.functionalPullback_isHom (Sum.map id g))
    (J.functionalPullback_isHom (Sum.map id g)) hfree

theorem unionFree_functionalPullback (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (g : Data' → Data)
    (hfree : RootedPatternFamilies.UnionFree F G J) :
    RootedPatternFamilies.UnionFree F
      (G.functionalPullback (Sum.map id g)) (J.functionalPullback (Sum.map id g)) :=
  unionFree_of_homs F _ _ G J g
    (G.functionalPullback_isHom (Sum.map id g))
    (J.functionalPullback_isHom (Sum.map id g)) hfree

end FinitePullback

variable [Fintype Roots]

/-- Delete all data vertices outside a finite set, retaining every named
root. The empty data set is permitted and no replacement vertex is chosen. -/
theorem free_dataSubtype (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (hfree : RootedPatternFamilies.Free F G J) :
    RootedPatternFamilies.Free F
      (G.functionalPullback (Sum.map id (fun a : ↥S => a.val)))
      (J.functionalPullback (Sum.map id (fun a : ↥S => a.val))) :=
  free_functionalPullback F G J (fun a : ↥S => a.val) hfree

theorem unionFree_dataSubtype (F : Finset (RootedPatternFamilies.Packed Roots))
    (G J : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (hfree : RootedPatternFamilies.UnionFree F G J) :
    RootedPatternFamilies.UnionFree F
      (G.functionalPullback (Sum.map id (fun a : ↥S => a.val)))
      (J.functionalPullback (Sum.map id (fun a : ↥S => a.val))) :=
  unionFree_functionalPullback F G J (fun a : ↥S => a.val) hfree

end TuranUniversality.StructuralThree.RootedPatternTransport
