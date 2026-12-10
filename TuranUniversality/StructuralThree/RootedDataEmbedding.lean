module

public import TuranUniversality.StructuralThree.RootedDataRestriction

@[expose] public section

/-! # Injective changes of the data carrier with every root fixed

These lemmas include disjoint-union relabeling of declared and ambiguous
data. Their score identities require zero weights off the embedding's
range; no edge completion or extra legality assumption is hidden in them.
-/

namespace TuranUniversality.StructuralThree.RootedDataEmbedding

open scoped BigOperators
open RootedGraphSplit DecodedMatchingExtraction

universe u v w t
variable {Roots : Type u} {Data : Type v} {Data' : Type w} {Kind : Type t}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Data]
  [Fintype Data'] [DecidableEq Data']

def embedding (f : Data' ↪ Data) : Roots ⊕ Data' ↪ Roots ⊕ Data where
  toFun := Sum.map id f
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all only [Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, id_eq]
    exact f.injective h

noncomputable def graph (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data) :
    RGraph (Roots ⊕ Data') 3 := G.functionalPullback (Sum.map id f)

theorem graph_eq_pullback (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data) :
    graph G f = G.pullback (embedding f) := by
  apply RGraph.ext
  ext e
  simp only [graph, RGraph.mem_functionalPullback, RGraph.mem_pullback,
    Finset.map_eq_image, embedding]
  rfl

theorem mem_graph (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (e : Finset (Roots ⊕ Data')) :
    e ∈ (graph G f).edges ↔ e.image (Sum.map id f) ∈ G.edges := by
  rw [graph, RGraph.mem_functionalPullback]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hi : Function.Injective (Sum.map (id : Roots → Roots) f) := (embedding f).injective
  have hc := G.uniform _ h
  rwa [Finset.card_image_of_injective e hi] at hc

theorem isOuter (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (hG : RootShadow.IsOuter G) : RootShadow.IsOuter (graph G f) := by
  intro e he
  obtain ⟨r,hr⟩ := hG _ ((mem_graph G f e).mp he)
  obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hr
  cases v with
  | inl i => exact ⟨i,hv⟩
  | inr a => simp at heq

theorem twoRoot_edge (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (i j : Roots) (a : Data') :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data')) ∈ (graph G f).edges ↔
      ({Sum.inl i, Sum.inl j, Sum.inr (f a)} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [mem_graph]
  simp

theorem candidates [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (f : Data' ↪ Data) (a : Data') :
    GuardedRootCode.candidates E (graph G f) a = GuardedRootCode.candidates E G (f a) := by
  classical
  ext k
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and,
    GuardedRootCode.CodeCompatible, twoRoot_edge]

theorem candidates_outer [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (f : Data' ↪ Data) (a : Data') :
    GuardedRootCode.candidates E (outer (graph G f)) a =
      GuardedRootCode.candidates E (outer G) (f a) := by
  rw [RootedDataRestriction.candidates_outer, RootedDataRestriction.candidates_outer,
    candidates]

theorem adjacent (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data) (a b : Data') :
    RootShadow.Adjacent (graph G f) a b ↔ RootShadow.Adjacent G (f a) (f b) := by
  unfold RootShadow.Adjacent
  simp only [mem_graph, Finset.image_insert, Finset.image_singleton,
    Sum.map_inl, Sum.map_inr, id_eq]

theorem covered (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (S : Finset Data) (hS : Covered G S) (hf : ∀ a, f a ∈ S) :
    Covered (graph G f) Finset.univ := by
  intro a _ b _ hab
  exact (adjacent G f a b).mpr (hS (f a) (hf a) (f b) (hf b)
    (fun heq => hab (f.injective heq)))

theorem free (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data) (hG : RootedGraphPatterns.Free F G) :
    RootedGraphPatterns.Free F (graph G f) :=
  RootedGraphPatterns.free_functionalPullback F G f hG

theorem edgePolynomial (G : RGraph (Roots ⊕ Data) 3) (f : Data' ↪ Data)
    (z : Roots → ℝ) (x : Data → ℝ) (hzero : ∀ a, a ∉ Set.range f → x a = 0) :
    (graph G f).edgePolynomial (Sum.elim z (x ∘ f)) = G.edgePolynomial (Sum.elim z x) := by
  rw [graph_eq_pullback]
  have heq : Sum.elim z x ∘ (embedding f) = Sum.elim z (x ∘ f) := by
    funext a
    cases a <;> rfl
  rw [← heq]
  apply G.edgePolynomial_pullback (embedding f) (Sum.elim z x)
  intro a ha
  cases a with
  | inl r => exact False.elim (ha ⟨Sum.inl r,rfl⟩)
  | inr a =>
      apply hzero a
      rintro ⟨b,hb⟩
      exact ha ⟨Sum.inr b, congrArg Sum.inr hb⟩

omit [DecidableEq Data] [DecidableEq Data'] in
theorem mass [Fintype Data] (f : Data' ↪ Data) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ Set.range f → x a = 0) :
    (∑ a : Data', x (f a)) = ∑ a : Data, x a := by
  apply Fintype.sum_of_injective f f.injective
  · exact hzero
  · intro a
    rfl

omit [DecidableEq Roots] [DecidableEq Data] [DecidableEq Data'] in
theorem probability [Fintype Data] (f : Data' ↪ Data) (z : Roots → ℝ) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ Set.range f → x a = 0) (h : ProbabilityWeights (Sum.elim z x)) :
    ProbabilityWeights (Sum.elim z (x ∘ f)) := by
  refine ⟨?_, ?_⟩
  · intro a
    cases a with
    | inl r => exact h.1 (Sum.inl r)
    | inr a => exact h.1 (Sum.inr (f a))
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      mass f x hzero] using h.2

theorem typeMass [Fintype Data] [Fintype Kind] [DecidableEq Kind]
    (f : Data' ↪ Data) (kind : Data → Kind) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ Set.range f → x a = 0) :
    (typePartition (kind ∘ f)).mass (x ∘ f) = (typePartition kind).mass x := by
  funext A
  simp only [Weighted.TypePartition.mass, typePartition, Finset.sum_filter,
    Function.comp_apply]
  apply mass f (fun a => if kind a = A then x a else 0)
  intro a ha
  split_ifs
  · exact hzero a ha
  · rfl

end TuranUniversality.StructuralThree.RootedDataEmbedding
