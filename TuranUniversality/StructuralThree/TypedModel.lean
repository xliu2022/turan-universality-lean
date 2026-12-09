module

public import TuranUniversality.StructuralThree.TypedData
public import TuranUniversality.Weighted.LinkModel

@[expose] public section

/-! # Actual typed rooted three-graphs

The graph is constructed from complete root triples, genuine matching-code
root links, specified finite one-root links, and an actual inner three-graph.
The polynomial identity counts these four edge shapes on the same carrier.
-/

namespace TuranUniversality

open scoped BigOperators
open Weighted

universe u v w

namespace Weighted.RootedModel

variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

/-- Inclusion of each of the four actual link families implies edge inclusion. -/
theorem edges_subset_of_links (M N : RootedModel Roots Data)
    (h3 : M.rootTriples ⊆ N.rootTriples)
    (h2 : ∀ d, M.rootLink d ⊆ N.rootLink d)
    (h1 : ∀ r, M.dataLink r ⊆ N.dataLink r)
    (h0 : M.dataTriples ⊆ N.dataTriples) : M.edges ⊆ N.edges := by
  rintro ⟨p, q⟩ hpq
  have hcard := M.uniform (p, q) hpq
  change p.card + q.card = 3 at hcard
  have hp : p.card = 0 ∨ p.card = 1 ∨ p.card = 2 ∨ p.card = 3 := by omega
  rcases hp with hp | hp | hp | hp
  · have he : p = ∅ := Finset.card_eq_zero.mp hp
    subst p
    exact (N.mem_dataTriples q).mp (h0 ((M.mem_dataTriples q).mpr hpq))
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hp
    exact (N.mem_dataLink r q).mp (h1 r ((M.mem_dataLink r q).mpr hpq))
  · have hq : q.card = 1 := by omega
    obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hq
    exact (N.mem_rootLink d p).mp (h2 d ((M.mem_rootLink d p).mpr hpq))
  · have he : q = ∅ := Finset.card_eq_zero.mp (by omega)
    subst q
    exact (N.mem_rootTriples p).mp (h3 ((M.mem_rootTriples p).mpr hpq))

theorem toRGraph_edges_mono (M N : RootedModel Roots Data) (h : M.edges ⊆ N.edges) :
    M.toRGraph.edges ⊆ N.toRGraph.edges :=
  Finset.image_subset_image h

end Weighted.RootedModel

namespace StructuralThree.TypedModel

variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [DecidableEq Roots] [Fintype Roots] [DecidableEq Data] [Fintype Data]
  [DecidableEq Kinds] [Fintype Kinds]

/-- Concrete link data; the supplied inner graph is retained in full. -/
def links (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) : LinkData Roots Data where
  rootTriples := Finset.univ.powersetCard 3
  rootLink d := codePairs C (kind d)
  dataLink := L
  dataTriples := J.edges
  rootTriples_uniform _ hp := (Finset.mem_powersetCard.mp hp).2
  rootLink_uniform _ _ hp := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
  dataLink_uniform := hL
  dataTriples_uniform := J.uniform

def model (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) : RootedModel Roots Data :=
  (links C kind L hL J).model

/-- Exact edge polynomial, grouped by physical type only in the sum. -/
theorem edgePolynomial (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) :
    (model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x) =
      elementary Finset.univ z 3 +
      (∑ A, codeCoefficient C z A * (typePartition kind).mass x A) +
      (∑ r, z r * ∑ p ∈ L r, ∏ d ∈ p, x d) + J.edgePolynomial x := by
  rw [RootedModel.edgePolynomial_links]
  simp only [model, LinkData.model_rootTriples, LinkData.model_rootLink,
    LinkData.model_dataLink, LinkData.model_dataTriples, links]
  change elementary Finset.univ z 3 + (∑ d, x d * codeCoefficient C z (kind d)) +
    (∑ r, z r * ∑ p ∈ L r, ∏ d ∈ p, x d) + J.edgePolynomial x = _
  rw [sum_by_types]

omit [DecidableEq Kinds] in
/-- A graph with compatible codes and sublinks is an actual subgraph of
the constructed complete link model. -/
theorem edges_subset (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (M : RootedModel Roots Data)
    (hcode : ∀ d, kind d ∈ C.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ L r) (hinner : M.dataTriples ⊆ J.edges) :
    M.edges ⊆ (model C kind L hL J).edges := by
  apply M.edges_subset_of_links
  · intro p hp
    simpa only [model, LinkData.model_rootTriples, links] using
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, M.rootTriples_uniform p hp⟩
  · intro d
    simpa only [model, LinkData.model_rootLink, links, codePairs] using
      C.rootLink_subset_complement M d (kind d) (hcode d)
  · simpa only [model, LinkData.model_dataLink, links] using hlinks
  · simpa only [model, LinkData.model_dataTriples, links] using hinner

theorem edgePolynomial_le (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (M : RootedModel Roots Data)
    (hcode : ∀ d, kind d ∈ C.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ L r) (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      elementary Finset.univ z 3 +
      (∑ A, codeCoefficient C z A * (typePartition kind).mass x A) +
      (∑ r, z r * ∑ p ∈ L r, ∏ d ∈ p, x d) + J.edgePolynomial x := by
  rw [← edgePolynomial C kind L hL J z x]
  apply RGraph.edgePolynomial_mono _ _
    (M.toRGraph_edges_mono _ (edges_subset C kind L hL J M hcode hlinks hinner))
  intro v
  cases v with
  | inl r => exact hz r
  | inr d => exact hx d

end StructuralThree.TypedModel

end TuranUniversality
