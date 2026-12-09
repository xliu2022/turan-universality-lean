module

public import TuranUniversality.StructuralThree.PhysicalScore
public import TuranUniversality.StructuralThree.EdgeLoss

@[expose] public section

/-! # Exact loss for an unsaturated physical presentation

In addition to the physical square defects, an actual subgraph loses precisely
the weight of its missing allowed triples. Both losses are nonnegative at a
nonnegative weighting. Equality at positive weights therefore forces actual
edge saturation; it is not merely an equality between scalar proxies.
-/

namespace TuranUniversality.StructuralThree.SaturatedPresentation

open scoped BigOperators
open Weighted

universe u v w t c

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def saturationLoss (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (z : Roots → ℝ) (x : Data → ℝ) : ℝ :=
  P.model.toRGraph.missingEdgeWeight M.toRGraph (Sum.elim z x)

omit [Fintype Modules] [DecidableEq Modules] in
theorem saturationLoss_nonneg (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) : 0 ≤ P.saturationLoss M z x := by
  apply RGraph.missingEdgeWeight_nonneg
  intro v
  cases v with
  | inl r => exact hz r
  | inr d => exact hx d

/-- The raw score with both losses displayed, obtained from the actual edge
inclusion. The identity itself permits signed weights. -/
theorem edgePolynomial_eq_sub_losses (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) :
    M.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x -
        P.saturationLoss M z x + P.inner.edgePolynomial x := by
  rw [P.model.toRGraph.edgePolynomial_eq_sub_missingEdgeWeight M.toRGraph
    (M.toRGraph_edges_mono _ (P.edges_subset M hcode hlinks hinner)), P.edgePolynomial]
  unfold saturationLoss
  ring

theorem edgePolynomial_le_phi_add_inner_of_sublinks
    (P : SaturatedPresentation S Data Components) (M : RootedModel Roots Data)
    (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      S.phi z ((typePartition P.kind).mass x) + P.inner.edgePolynomial x := by
  rw [P.edgePolynomial_eq_sub_losses M hcode hlinks hinner]
  linarith [P.weightedDefect_nonneg z x hz, P.saturationLoss_nonneg M z x hz hx]

/-- Attaining the defect-free score forces both genuine losses to vanish. -/
theorem zero_losses_of_score_eq (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (heq : M.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) + P.inner.edgePolynomial x) :
    P.weightedDefect z x = 0 ∧ P.saturationLoss M z x = 0 := by
  have hid := P.edgePolynomial_eq_sub_losses M hcode hlinks hinner z x
  have hQ := P.weightedDefect_nonneg z x hz
  have hR := P.saturationLoss_nonneg M z x hz hx
  constructor <;> linarith

/-- At a positive weighting, equality forces saturation of the actual graph. -/
theorem toRGraph_eq_of_score_eq (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 < z r) (hx : ∀ d, 0 < x d)
    (heq : M.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) + P.inner.edgePolynomial x) :
    M.toRGraph = P.model.toRGraph := by
  have hzero := (P.zero_losses_of_score_eq M hcode hlinks hinner z x
    (fun r => (hz r).le) (fun d => (hx d).le) heq).2
  have hsub := M.toRGraph_edges_mono _ (P.edges_subset M hcode hlinks hinner)
  apply RGraph.ext
  apply Finset.Subset.antisymm hsub
  apply (P.model.toRGraph.missingEdgeWeight_eq_zero_iff M.toRGraph (Sum.elim z x) ?_).mp hzero
  intro e _ v _
  cases v with
  | inl r => exact hz r
  | inr d => exact hx d

end TuranUniversality.StructuralThree.SaturatedPresentation
