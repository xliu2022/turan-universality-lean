module

public import TuranUniversality.StructuralThree.CoarseEnvelope
public import TuranUniversality.StructuralThree.InnerNormalization
public import TuranUniversality.StructuralThree.PhysicalScore

@[expose] public section

/-! # Coarse localization from an actual inner Lagrangian gap

The hypothesis here concerns the Lagrangian of the specified finite inner graph.
Its cubic reward bound follows from the proved normalization theorem. The
resulting mass estimate applies to every compatible actual unsaturated graph.
Obtaining a uniform gap from the intended forbidden inner family is separate.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w t c

/-- The actual inner graph supplies the required reward bound when its
factorial-normalized Lagrangian has the stated gap. -/
theorem inner_reward_bound_of_lagrangian_gap {Data : Type t}
    [Fintype Data] [DecidableEq Data] (J : RGraph Data 3) (x : Data → ℝ)
    (ε : ℝ) (hx : ∀ d, 0 ≤ x d) (hgap : J.lagrangian ≤ 1 - 6 * ε) :
    J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3 := by
  have hnorm := normalized_edgePolynomial_three_le_lagrangian_mass J Finset.univ
    (fun e _ => Finset.subset_univ e) x (fun d _ => hx d)
  have hmass : 0 ≤ (∑ d, x d) ^ 3 := pow_nonneg (Finset.sum_nonneg fun d _ => hx d) 3
  have hreward := mul_le_mul_of_nonneg_right hgap hmass
  unfold innerMass at hnorm
  nlinarith

namespace SaturatedPresentation

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

omit [Fintype Modules] [DecidableEq Modules] in
theorem edgePolynomial_coarseEnvelope (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1)
    (hgap : P.inner.lagrangian ≤ 1 - 6 * ε) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) ≤
      coeffA (Fintype.card Roots) + (∑ d, x d) / (2 * (Fintype.card Roots : ℝ)) +
      (∑ d, x d) ^ 2 / (Fintype.card Roots : ℝ) - ε * (∑ d, x d) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z :=
  CoarseEnvelope.typedModel_relaxed_bound S.codes P.kind P.dataLink P.dataLink_uniform
    P.inner z x ε hq hz hx hmass (inner_reward_bound_of_lagrangian_gap P.inner x ε hx hgap)

theorem edgePolynomial_coarseEnvelope_of_sublinks
    (P : SaturatedPresentation S Data Components) (M : RootedModel Roots Data)
    (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1)
    (hgap : P.inner.lagrangian ≤ 1 - 6 * ε) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      coeffA (Fintype.card Roots) + (∑ d, x d) / (2 * (Fintype.card Roots : ℝ)) +
      (∑ d, x d) ^ 2 / (Fintype.card Roots : ℝ) - ε * (∑ d, x d) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z := by
  have hsub : M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      P.model.toRGraph.edgePolynomial (Sum.elim z x) := by
    rw [P.edgePolynomial]
    exact P.edgePolynomial_le M hcode hlinks hinner z x hz hx
  exact hsub.trans (P.edgePolynomial_coarseEnvelope z x ε hq hz hx hmass hgap)

/-- A compatible actual graph above the root-only baseline has small total
data mass. The gap is a condition on its actual allowed inner payload. -/
theorem dataMass_sq_le_of_sublinks (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1) (hε : 0 < ε)
    (hgap : P.inner.lagrangian ≤ 1 - 6 * ε)
    (hscore : coeffA (Fintype.card Roots) ≤ M.toRGraph.edgePolynomial (Sum.elim z x)) :
    (∑ d, x d) ^ 2 ≤ 3 / (2 * ε * (Fintype.card Roots : ℝ)) := by
  have hsub : M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      P.model.toRGraph.edgePolynomial (Sum.elim z x) := by
    rw [P.edgePolynomial]
    exact P.edgePolynomial_le M hcode hlinks hinner z x hz hx
  exact CoarseEnvelope.typedModel_dataMass_sq_le S.codes P.kind P.dataLink P.dataLink_uniform
    P.inner z x ε hq hz hx hmass hε
    (inner_reward_bound_of_lagrangian_gap P.inner x ε hx hgap) (hscore.trans hsub)

theorem dataMass_le_sqrt_of_sublinks (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1) (hε : 0 < ε)
    (hgap : P.inner.lagrangian ≤ 1 - 6 * ε)
    (hscore : coeffA (Fintype.card Roots) ≤ M.toRGraph.edgePolynomial (Sum.elim z x)) :
    (∑ d, x d) ≤ Real.sqrt (3 / (2 * ε * (Fintype.card Roots : ℝ))) :=
  Real.le_sqrt_of_sq_le
    (P.dataMass_sq_le_of_sublinks M hcode hlinks hinner z x ε hq hz hx hmass hε hgap hscore)

end SaturatedPresentation

end TuranUniversality.StructuralThree
