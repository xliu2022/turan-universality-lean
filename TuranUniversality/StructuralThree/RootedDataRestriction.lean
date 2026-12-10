module

public import TuranUniversality.StructuralThree.RootedGraphPatterns
public import TuranUniversality.StructuralThree.RootedGraphSplit
public import TuranUniversality.StructuralThree.DecodedMatchingExtraction
public import TuranUniversality.StructuralThree.TypedData
public import TuranUniversality.Hypergraph.Restriction

@[expose] public section

/-! # Removing only zero-weight data vertices

All named roots are retained. Actual two-root candidate sets and root-shadow
adjacencies are preserved exactly. Restriction therefore turns coverage of
the positive data support into coverage of the entire new data carrier,
without requiring the inner decoration to be part of that carrier.
-/

namespace TuranUniversality.StructuralThree.RootedDataRestriction

open scoped BigOperators
open RootedGraphSplit DecodedMatchingExtraction

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Data]

def embedding (S : Finset Data) : Roots ⊕ ↥S ↪ Roots ⊕ Data where
  toFun := Sum.map id Subtype.val
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

noncomputable def graph (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) :
    RGraph (Roots ⊕ ↥S) 3 :=
  G.functionalPullback (Sum.map id Subtype.val)

theorem graph_eq_pullback (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) :
    graph G S = G.pullback (embedding S) := by
  apply RGraph.ext
  ext e
  simp only [graph, RGraph.mem_functionalPullback, RGraph.mem_pullback,
    Finset.map_eq_image, embedding]
  rfl

theorem mem_graph (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (e : Finset (Roots ⊕ ↥S)) :
    e ∈ (graph G S).edges ↔ e.image (Sum.map id Subtype.val) ∈ G.edges := by
  rw [graph, RGraph.mem_functionalPullback]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hc := G.uniform _ h
  have hi : Function.Injective (Sum.map (id : Roots → Roots) (Subtype.val : ↥S → Data)) :=
    (embedding S).injective
  rw [Finset.card_image_of_injective e hi] at hc
  exact hc

theorem isOuter (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (hG : RootShadow.IsOuter G) : RootShadow.IsOuter (graph G S) := by
  intro e he
  obtain ⟨r, hr⟩ := hG _ ((mem_graph G S e).mp he)
  obtain ⟨v, hv, hvr⟩ := Finset.mem_image.mp hr
  cases v with
  | inl i => exact ⟨i, hv⟩
  | inr a => simp at hvr

omit [Fintype Roots] in
theorem outer_eq (G : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G) :
    outer G = G := by
  apply RGraph.ext
  ext e
  rw [mem_outer]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  obtain ⟨r, hr⟩ := hG e he
  exact ⟨r, Finset.mem_toLeft.mpr hr⟩

theorem twoRoot_edge (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (i j : Roots) (a : ↥S) :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ ↥S)) ∈ (graph G S).edges ↔
      ({Sum.inl i, Sum.inl j, Sum.inr a.val} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [mem_graph]
  simp

theorem candidates [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (a : ↥S) :
    GuardedRootCode.candidates E (graph G S) a = GuardedRootCode.candidates E G a.val := by
  classical
  ext k
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and,
    GuardedRootCode.CodeCompatible, twoRoot_edge]

omit [Fintype Roots] in
theorem candidates_outer [Fintype Kind] [DecidableEq Kind]
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    GuardedRootCode.candidates E (outer G) a = GuardedRootCode.candidates E G a := by
  classical
  ext k
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and,
    GuardedRootCode.CodeCompatible, mem_outer]
  have hnonempty (i j : Roots) :
      ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)).toLeft.Nonempty :=
    ⟨i, Finset.mem_toLeft.mpr (by simp)⟩
  simp only [hnonempty, and_true]

theorem adjacent (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (a b : ↥S) :
    RootShadow.Adjacent (graph G S) a b ↔ RootShadow.Adjacent G a.val b.val := by
  unfold RootShadow.Adjacent
  simp only [mem_graph, Finset.image_insert, Finset.image_singleton,
    Sum.map_inl, Sum.map_inr, id_eq]

theorem covered (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (hS : Covered G S) :
    Covered (graph G S) Finset.univ := by
  intro a _ b _ hab
  exact (adjacent G S a b).mpr (hS a.val a.property b.val b.property
    (fun h => hab (Subtype.ext h)))

theorem covered_outer (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (hS : Covered (outer G) S) : Covered (outer (graph G S)) Finset.univ := by
  intro a _ b _ hab
  apply (RootShadow.adjacent_outerGraph_iff (graph G S) a b).mpr
  apply (adjacent G S a b).mpr
  exact (RootShadow.adjacent_outerGraph_iff G a.val b.val).mp
    (hS a.val a.property b.val b.property (fun h => hab (Subtype.ext h)))

theorem free (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data) (hG : RootedGraphPatterns.Free F G) :
    RootedGraphPatterns.Free F (graph G S) :=
  RootedGraphPatterns.free_dataSubtype F G S hG

theorem edgePolynomial (G : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (z : Roots → ℝ) (x : Data → ℝ) (hzero : ∀ a, a ∉ S → x a = 0) :
    (graph G S).edgePolynomial (Sum.elim z (fun a => x a.val)) =
      G.edgePolynomial (Sum.elim z x) := by
  rw [graph_eq_pullback]
  have hf : Sum.elim z x ∘ (embedding S) = Sum.elim z (fun a : ↥S => x a.val) := by
    funext a
    cases a <;> rfl
  rw [← hf]
  apply G.edgePolynomial_pullback (embedding S) (Sum.elim z x)
  intro a ha
  cases a with
  | inl r => exact False.elim (ha ⟨Sum.inl r, rfl⟩)
  | inr a =>
      apply hzero a
      intro hS
      exact ha ⟨Sum.inr ⟨a,hS⟩, rfl⟩

omit [DecidableEq Data] in
theorem mass [Fintype Data] (S : Finset Data) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ S → x a = 0) :
    (∑ a : ↥S, x a.val) = ∑ a : Data, x a := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro a ha
    apply hzero a
    intro hS
    exact ha ⟨⟨a,hS⟩,rfl⟩
  · intro a
    rfl

omit [DecidableEq Roots] [DecidableEq Data] in
theorem probability [Fintype Data] (S : Finset Data) (z : Roots → ℝ) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ S → x a = 0) (h : ProbabilityWeights (Sum.elim z x)) :
    ProbabilityWeights (Sum.elim z (fun a : ↥S => x a.val)) := by
  refine ⟨?_, ?_⟩
  · intro a
    cases a with
    | inl r => exact h.1 (Sum.inl r)
    | inr a => exact h.1 (Sum.inr a.val)
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mass S x hzero] using h.2

theorem typeMass [Fintype Data] [Fintype Kind] [DecidableEq Kind]
    (S : Finset Data) (kind : Data → Kind) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ S → x a = 0) :
    (typePartition (fun a : ↥S => kind a.val)).mass (fun a => x a.val) =
      (typePartition kind).mass x := by
  funext A
  simp only [Weighted.TypePartition.mass, typePartition, Finset.sum_filter]
  apply mass S (fun a => if kind a = A then x a else 0)
  intro a ha
  split_ifs
  · exact hzero a ha
  · rfl

end TuranUniversality.StructuralThree.RootedDataRestriction
