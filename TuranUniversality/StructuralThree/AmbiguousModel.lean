module

public import TuranUniversality.StructuralThree.AmbiguousPairs
public import TuranUniversality.StructuralThree.PhysicalScore

/-! # Actual rooted three-graphs with declared and ambiguous vertices

Declared vertices retain their actual physical links.  Each ambiguous vertex
has the common root-pair link of its specified candidate set, and every root
allows all mixed pairs.  The entire supplied inner graph on the sum carrier
is retained.  All identities allow signed weights and arbitrary candidate
sets; a lower bound on candidate-set size is needed only in later cap bounds.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.AmbiguousModel

open scoped BigOperators
open Weighted

universe u v w t c a

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb]
  {S : ScalarData Roots Kinds Modules}

def rootLink (P : SaturatedPresentation S Declared Components) (I : Amb → Finset Kinds) :
    Declared ⊕ Amb → Finset (Finset Roots) :=
  Sum.elim (fun d => codePairs S.codes (P.kind d))
    (fun b => commonCodePairs S.codes (I b))

omit [Fintype Modules] [DecidableEq Modules] [Fintype Amb] [DecidableEq Amb] in
theorem rootLink_uniform (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (d : Declared ⊕ Amb) (p : Finset Roots)
    (hp : p ∈ rootLink P I d) : p.card = 2 := by
  cases d with
  | inl d =>
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2
  | inr b =>
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2

/-- The actual four link families, with the supplied inner graph unchanged. -/
def links (P : SaturatedPresentation S Declared Components) (I : Amb → Finset Kinds)
    (J : RGraph (Declared ⊕ Amb) 3) : LinkData Roots (Declared ⊕ Amb) where
  rootTriples := Finset.univ.powersetCard 3
  rootLink := rootLink P I
  dataLink r := AmbiguousPairs.link (P.dataLink r)
  dataTriples := J.edges
  rootTriples_uniform _ hp := (Finset.mem_powersetCard.mp hp).2
  rootLink_uniform := rootLink_uniform P I
  dataLink_uniform r := AmbiguousPairs.link_uniform (P.dataLink r) (P.dataLink_uniform r)
  dataTriples_uniform := J.uniform

def model (P : SaturatedPresentation S Declared Components) (I : Amb → Finset Kinds)
    (J : RGraph (Declared ⊕ Amb) 3) : RootedModel Roots (Declared ⊕ Amb) :=
  (links P I J).model

theorem commonCodePairs_disjoint_iff (C : CodeSystem Roots Kinds)
    (I : Finset Kinds) (A : Kinds) (hq : 0 < Fintype.card Roots) :
    Disjoint (commonCodePairs C I) (C.missing A).pairs ↔ A ∈ I := by
  constructor
  · intro hdisj
    by_contra hAI
    have hc := (C.missing A).card_cover
    simp only [Finset.card_univ] at hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (C.missing A).pairs.card by omega)
    have hcommon : p ∈ commonCodePairs C I := by
      apply Finset.mem_filter.mpr
      refine ⟨(C.missing A).subset_pairs hp, ?_⟩
      intro B hBI hmissing
      have hAB : A ≠ B := by
        intro h
        subst B
        exact hAI hBI
      exact Finset.disjoint_left.mp (C.disjoint A B hAB) hp hmissing
    exact Finset.disjoint_left.mp hdisj hcommon hp
  · intro hAI
    apply Finset.disjoint_left.mpr
    intro p hp hmissing
    exact (Finset.mem_filter.mp hp).2 A hAI hmissing

omit [Fintype Modules] [DecidableEq Modules] in
/-- At positive root order, the prescribed candidate set is exactly the actual
candidate set of the constructed ambiguous vertex. -/
theorem candidates_inr (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (b : Amb) (hq : 0 < Fintype.card Roots) :
    S.codes.candidates (model P I J) (Sum.inr b) = I b := by
  ext A
  rw [S.codes.mem_candidates]
  simp only [model, LinkData.model_rootLink, links, rootLink, Sum.elim_inr]
  exact commonCodePairs_disjoint_iff S.codes (I b) A hq

omit [Fintype Modules] [DecidableEq Modules] in
theorem ambiguous_inr (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (b : Amb) (hq : 0 < Fintype.card Roots) (hI : 2 ≤ (I b).card) :
    S.codes.Ambiguous (model P I J) (Sum.inr b) := by
  unfold CodeSystem.Ambiguous
  rw [candidates_inr P I J b hq]
  exact hI

omit [Fintype Modules] [DecidableEq Modules] [DecidableEq Amb] in
theorem sum_rootLink_weight (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ d : Declared ⊕ Amb, Sum.elim x a d * ∑ p ∈ rootLink P I d, ∏ r ∈ p, z r) =
      (∑ A, codeCoefficient S.codes z A * (typePartition P.kind).mass x A) +
      ∑ b, commonCodeCoefficient S.codes z (I b) * a b := by
  rw [Fintype.sum_sum_type]
  change (∑ d, x d * codeCoefficient S.codes z (P.kind d)) +
    (∑ b, a b * commonCodeCoefficient S.codes z (I b)) = _
  rw [sum_by_types]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem sum_dataLink_weight (P : SaturatedPresentation S Declared Components)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (∑ r, z r * ∑ p ∈ AmbiguousPairs.link (P.dataLink r), ∏ d ∈ p, Sum.elim x a d) =
      rootMass z * elementary Finset.univ ((typePartition P.kind).mass x) 2 +
      S.correction z ((typePartition P.kind).mass x) - P.weightedDefect z x +
      rootMass z * ((∑ d, x d) * (∑ b, a b) +
        ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2) := by
  have hlink (r : Roots) :
      (∑ p ∈ AmbiguousPairs.link (P.dataLink r), ∏ d ∈ p, Sum.elim x a d) =
        (∑ p ∈ P.dataLink r, ∏ d ∈ p, x d) +
        ((∑ d, x d) * (∑ b, a b) + ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2) := by
    rw [AmbiguousPairs.link_weight _ (P.dataLink_uniform r)]
    ring
  simp_rw [hlink, mul_add]
  rw [Finset.sum_add_distrib, P.sum_dataLink_weight, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

/-- The exact score of the actual graph, retaining the ambiguous atomic term. -/
theorem edgePolynomial (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) =
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
      (∑ b, commonCodeCoefficient S.codes z (I b) * a b) +
      rootMass z * ((∑ d, x d) * (∑ b, a b) +
        ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2) +
      J.edgePolynomial (Sum.elim x a) := by
  rw [RootedModel.edgePolynomial_links]
  simp only [model, LinkData.model_rootTriples, LinkData.model_rootLink,
    LinkData.model_dataLink, LinkData.model_dataTriples, links]
  change elementary Finset.univ z 3 +
    (∑ d : Declared ⊕ Amb, Sum.elim x a d * ∑ p ∈ rootLink P I d, ∏ r ∈ p, z r) +
    (∑ r, z r * ∑ p ∈ AmbiguousPairs.link (P.dataLink r), ∏ d ∈ p, Sum.elim x a d) +
    J.edgePolynomial (Sum.elim x a) = _
  rw [sum_rootLink_weight, sum_dataLink_weight]
  unfold ScalarData.phi
  ring

theorem edgePolynomial_expanded (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) =
      elementary Finset.univ z 3 +
      (∑ A, codeCoefficient S.codes z A * (typePartition P.kind).mass x A) +
      (∑ b, commonCodeCoefficient S.codes z (I b) * a b) +
      rootMass z * elementary Finset.univ ((typePartition P.kind).mass x) 2 +
      S.correction z ((typePartition P.kind).mass x) - P.weightedDefect z x +
      rootMass z * ((∑ d, x d) * (∑ b, a b) +
        ((∑ b, a b) ^ 2 - ∑ b, (a b) ^ 2) / 2) +
      J.edgePolynomial (Sum.elim x a) := by
  rw [edgePolynomial]
  unfold ScalarData.phi
  ring

/-- Actual physical defects plus the actual ambiguous-vertex diagonal. -/
noncomputable def totalDefect (P : SaturatedPresentation S Declared Components)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) : ℝ :=
  P.weightedDefect z x + rootMass z / 2 * ∑ b, (a b) ^ 2

omit [DecidableEq Amb] in
theorem totalDefect_nonneg (P : SaturatedPresentation S Declared Components)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (hz : ∀ r, 0 ≤ z r) :
    0 ≤ totalDefect P z x a := by
  apply add_nonneg (P.weightedDefect_nonneg z x hz)
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun r _ => hz r) (by norm_num))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Equivalent budget form separating the nonnegative diagonal loss. -/
theorem edgePolynomial_budget (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) =
      S.phi z ((typePartition P.kind).mass x) +
      (∑ b, commonCodeCoefficient S.codes z (I b) * a b) +
      rootMass z * ((∑ d, x d) * (∑ b, a b) + (∑ b, a b) ^ 2 / 2) -
      totalDefect P z x a + J.edgePolynomial (Sum.elim x a) := by
  rw [edgePolynomial]
  unfold totalDefect
  ring

omit [Fintype Modules] [DecidableEq Modules] in
/-- Compatible observed links are genuine sublinks of the constructed graph. -/
theorem edges_subset (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges) : M.edges ⊆ (model P I J).edges := by
  apply M.edges_subset_of_links
  · intro p hp
    simpa only [model, LinkData.model_rootTriples, links] using
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, M.rootTriples_uniform p hp⟩
  · intro d
    cases d with
    | inl d =>
      simpa only [model, LinkData.model_rootLink, links, rootLink, Sum.elim_inl, codePairs] using
        S.codes.rootLink_subset_complement M (Sum.inl d) (P.kind d) (hdecl d)
    | inr b =>
      simp only [model, LinkData.model_rootLink, links, rootLink, Sum.elim_inr]
      intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, M.rootLink_uniform (Sum.inr b) p hp⟩, ?_⟩
      intro A hA hmissing
      exact Finset.disjoint_left.mp
        ((S.codes.mem_candidates M (Sum.inr b) A).mp (hamb b hA)) hp hmissing
  · simpa only [model, LinkData.model_dataLink, links] using hlinks
  · simpa only [model, LinkData.model_dataTriples, links] using hinner

omit [Fintype Modules] [DecidableEq Modules] in
theorem edgePolynomial_le (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) ≤
      (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) := by
  apply RGraph.edgePolynomial_mono _ _
    (M.toRGraph_edges_mono _ (edges_subset P I J M hdecl hamb hlinks hinner))
  intro d
  cases d with
  | inl r => exact hz r
  | inr d =>
    cases d with
    | inl d => exact hx d
    | inr b => exact ha b

end TuranUniversality.StructuralThree.AmbiguousModel
