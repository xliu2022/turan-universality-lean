module

public import TuranUniversality.StructuralThree.AmbiguousModel
public import TuranUniversality.StructuralThree.AmbiguityEnvelope
public import TuranUniversality.StructuralThree.InnerGapEnvelope
public import TuranUniversality.StructuralThree.EdgeLoss

/-! # Actual ambiguous scores and their capped envelope

The exact loss has three parts: the actual physical square defects, the
ambiguous atomic diagonal, and the weight of actual missing allowed edges.
An inner Lagrangian gap supplies the cubic reward estimate by the proved
normalization theorem.  Thus the final capped score bounds an actual graph,
including compatible unsaturated presentations on the same carrier.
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

theorem edgePolynomial_eq_ambiguousPhi (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) =
      S.ambiguousPhi z ((typePartition P.kind).mass x) I a - totalDefect P z x a +
        J.edgePolynomial (Sum.elim x a) := by
  rw [edgePolynomial_budget]
  unfold ScalarData.ambiguousPhi
  rw [typeMass_mass]

/-- Missing triples of the actual completion, on the original full carrier. -/
def saturationLoss (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) : ℝ :=
  (model P I J).toRGraph.missingEdgeWeight M.toRGraph (Sum.elim z (Sum.elim x a))

omit [Fintype Modules] [DecidableEq Modules] in
theorem saturationLoss_nonneg (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) :
    0 ≤ saturationLoss P I J M z x a := by
  apply RGraph.missingEdgeWeight_nonneg
  intro v
  cases v with
  | inl r => exact hz r
  | inr d =>
    cases d with
    | inl d => exact hx d
    | inr b => exact ha b

/-- Physical defects, atomic diagonal, and missing-edge weight, all explicit. -/
noncomputable def fullDefect (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) : ℝ :=
  totalDefect P z x a + saturationLoss P I J M z x a

theorem fullDefect_nonneg (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) :
    0 ≤ fullDefect P I J M z x a :=
  add_nonneg (totalDefect_nonneg P z x a hz)
    (saturationLoss_nonneg P I J M z x a hz hx ha)

/-- Exact score on actual sublinks; no sign assumptions are needed for this
identity.  Every missing edge is accounted for in `fullDefect`. -/
theorem edgePolynomial_eq_sub_fullDefect (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) =
      S.ambiguousPhi z ((typePartition P.kind).mass x) I a -
        fullDefect P I J M z x a + J.edgePolynomial (Sum.elim x a) := by
  rw [(model P I J).toRGraph.edgePolynomial_eq_sub_missingEdgeWeight M.toRGraph
    (M.toRGraph_edges_mono _ (edges_subset P I J M hdecl hamb hlinks hinner)),
    edgePolynomial_eq_ambiguousPhi]
  unfold fullDefect saturationLoss
  ring

theorem inner_reward_sum_bound (J : RGraph (Declared ⊕ Amb) 3)
    (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ)
    (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hgap : J.lagrangian ≤ 1 - 6 * ε) :
    J.edgePolynomial (Sum.elim x a) ≤
      (1 / 6 - ε) * ((∑ d, x d) + (∑ b, a b)) ^ 3 := by
  have hxa : ∀ v : Declared ⊕ Amb, 0 ≤ Sum.elim x a v := by
    intro v
    cases v with
    | inl d => exact hx d
    | inr b => exact ha b
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    inner_reward_bound_of_lagrangian_gap J (Sum.elim x a) ε hxa hgap

/-- The actual completed graph lies below the capped score, with its physical
and atomic losses retained and its reward supplied by the inner graph. -/
theorem edgePolynomial_le_cappedScore (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ)
    (hq : 0 < Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) (hI : ∀ b, 2 ≤ (I b).card)
    (hgap : J.lagrangian ≤ 1 - 6 * ε) :
    (model P I J).toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) ≤
      S.cappedScore z ((typePartition P.kind).mass x) (∑ b, a b)
        (totalDefect P z x a) ε := by
  rw [edgePolynomial_eq_ambiguousPhi]
  have hcap := S.ambiguousPhi_le_cappedPhi z ((typePartition P.kind).mass x) I a hq hz ha hI
  have hreward := inner_reward_sum_bound J x a ε hx ha hgap
  rw [← typeMass_mass P.kind x] at hreward
  unfold ScalarData.cappedScore
  linarith

/-- The same capped envelope for a compatible actual unsaturated graph.  The
loss supplied to the scalar theorem includes all three genuine losses. -/
theorem edgePolynomial_le_cappedScore_of_sublinks
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ)
    (hq : 0 < Fintype.card Roots) (hz : ∀ r, 0 ≤ z r)
    (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) (hI : ∀ b, 2 ≤ (I b).card)
    (hgap : J.lagrangian ≤ 1 - 6 * ε) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) ≤
      S.cappedScore z ((typePartition P.kind).mass x) (∑ b, a b)
        (fullDefect P I J M z x a) ε := by
  rw [edgePolynomial_eq_sub_fullDefect P I J M hdecl hamb hlinks hinner]
  have hcap := S.ambiguousPhi_le_cappedPhi z ((typePartition P.kind).mass x) I a hq hz ha hI
  have hreward := inner_reward_sum_bound J x a ε hx ha hgap
  rw [← typeMass_mass P.kind x] at hreward
  unfold ScalarData.cappedScore
  linarith

end TuranUniversality.StructuralThree.AmbiguousModel
