module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns
public import TuranUniversality.Density.WeightedHomPushforward

/-!
# Actual root-fixed pullback along any data map

Unlike an embedding, the data map may collapse a whole inner template to
one payload position.  Candidates are preserved exactly; guarded cores
project to guarded cores and therefore remain injective.  Inner endpoint
certificates are transported separately, without collapsing inner edges.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.RootedFunctionalPullback

open DecodedGuardedPatterns

universe u v w t s
variable {Roots : Type u} {Data : Type v} {Data' : Type w}
  {Kind : Type t} {Block : Type s}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Data'] [Fintype Data'] [Fintype Roots]

def graph (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data) :
    RGraph (Roots ⊕ Data') 3 := G.inverseImage (Sum.map id f)

theorem isHom (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data) :
    (graph G f).IsHom G (Sum.map id f) := G.inverseImage_projection _

theorem isOuter (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data)
    (hG : RootShadow.IsOuter G) : RootShadow.IsOuter (graph G f) := by
  intro e he
  obtain ⟨r, hr⟩ := hG _ (isHom G f _ he)
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hr
  cases v with
  | inl i => exact ⟨i, hv⟩
  | inr a => simp at heq

theorem twoRoot_edge (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data)
    (i j : Roots) (a : Data') (hij : i ≠ j) :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data')) ∈ (graph G f).edges ↔
      ({Sum.inl i, Sum.inl j, Sum.inr (f a)} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  simp [graph, RGraph.mem_inverseImage, hij]

theorem candidates [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (f : Data' → Data) (a : Data') :
    GuardedRootCode.candidates E (graph G f) a = GuardedRootCode.candidates E G (f a) := by
  ext k
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and,
    GuardedRootCode.CodeCompatible]
  constructor
  · intro h i j hij he
    exact h i j hij ((twoRoot_edge G f i j a hij).mpr he)
  · intro h i j hij he
    exact h i j hij ((twoRoot_edge G f i j a hij).mp he)

theorem relation (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (f : Data' → Data) (b : Block) (a c : Data')
    (h : Relation block (graph G f) b a c) : Relation block G b (f a) (f c) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, ?_⟩
  simpa only [Finset.image_insert, Finset.image_singleton, Sum.map_inl,
    Sum.map_inr, id_eq] using isHom G f _ he

theorem adjacent (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data) (a c : Data')
    (h : RootShadow.Adjacent (graph G f) a c) : RootShadow.Adjacent G (f a) (f c) := by
  obtain ⟨i, he⟩ := h
  refine ⟨i, ?_⟩
  simpa only [Finset.image_insert, Finset.image_singleton, Sum.map_inl,
    Sum.map_inr, id_eq] using isHom G f _ he

theorem guarded {n : ℕ} (G : RGraph (Roots ⊕ Data) 3) (f : Data' → Data)
    (a : Fin n → Data') (h : CoreGuarded (graph G f) a) : CoreGuarded G (f ∘ a) :=
  fun i j hij => adjacent G f (a i) (a j) (h i j hij)

/-- Endpoint witnesses may be reselected in an auxiliary target graph.
Only their designated data endpoint must be preserved. -/
theorem occurs [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (K : RGraph (Roots ⊕ Data') 3) (f : Data' → Data)
    (hend : ∀ a, EndpointPatternLegality.HasInnerEdge K (Sum.inr a) →
      EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a)))
    (P : Pattern Kind Block) (h : Occurs E block (graph G f) K P) :
    Occurs E block G J P := by
  obtain ⟨a, ha, hatoms⟩ := h
  have hg := guarded G f a ha
  refine ⟨f ∘ a, hg, ?_⟩
  intro atom hm
  have hh := hatoms atom hm
  cases atom with
  | candidate i k =>
    change k ∈ GuardedRootCode.candidates E G (f (a i))
    rw [← candidates E G f]
    exact hh
  | declared i k =>
    change GuardedRootCode.candidates E G (f (a i)) = {k}
    rw [← candidates E G f]
    exact hh
  | relation b i j => exact relation block G f b (a i) (a j) hh
  | endpoint i => exact hend (a i) hh
  | distinct i j =>
    apply hg.injective G (f ∘ a) |>.ne
    exact fun he => hh (congrArg a he)

theorem free [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (K : RGraph (Roots ⊕ Data') 3) (f : Data' → Data)
    (hend : ∀ a, EndpointPatternLegality.HasInnerEdge K (Sum.inr a) →
      EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a)))
    (hfree : Free E block L G J) : Free E block L (graph G f) K := by
  intro P hP h
  exact hfree P hP (occurs E block G J K f hend P h)

theorem edgePolynomial [Fintype Data] (G : RGraph (Roots ⊕ Data) 3)
    (f : Data' → Data) (x : Roots ⊕ Data' → ℝ) :
    (graph G f).edgePolynomial x =
      G.edgePolynomial (Density.pushforwardWeight (Sum.map id f) x) :=
  G.edgePolynomial_inverseImage _ x

end TuranUniversality.StructuralThree.RootedFunctionalPullback
