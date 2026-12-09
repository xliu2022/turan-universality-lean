module

public import TuranUniversality.StructuralThree.SaturationLoss
public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # The normalized V5 raw-score identity

The inner coefficient is evaluated on the actual normalized inner weighting.
Thus the cubic reward below is the real inner graph's contribution, including
the case of zero inner mass. The project's Lagrangian includes the factor 6.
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

/-- The paper's saturated raw score, obtained by counting an actual graph and
normalizing its actual inner payload. Nonnegativity is needed only on `U`. -/
theorem edgePolynomial_normalized (P : SaturatedPresentation S Data Components)
    (U : Finset Data) (hU : ∀ e ∈ P.inner.edges, e ⊆ U)
    (z : Roots → ℝ) (x : Data → ℝ) (hx : ∀ d ∈ U, 0 ≤ x d) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
        innerCoefficient P.inner U x * (innerMass U x) ^ 3 := by
  rw [P.edgePolynomial, edgePolynomial_three_eq_innerCoefficient_mul P.inner U hU x hx]

/-- The exact unsaturated formula includes the actual missing-edge loss. -/
theorem edgePolynomial_eq_normalized_sub_losses
    (P : SaturatedPresentation S Data Components) (M : RootedModel Roots Data)
    (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (U : Finset Data) (hU : ∀ e ∈ P.inner.edges, e ⊆ U)
    (z : Roots → ℝ) (x : Data → ℝ) (hx : ∀ d ∈ U, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x -
        P.saturationLoss M z x + innerCoefficient P.inner U x * (innerMass U x) ^ 3 := by
  rw [P.edgePolynomial_eq_sub_losses M hcode hlinks hinner,
    edgePolynomial_three_eq_innerCoefficient_mul P.inner U hU x hx]

/-- The stated upper bound for compatible unsaturated presentations. -/
theorem edgePolynomial_le_normalized (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (U : Finset Data) (hU : ∀ e ∈ P.inner.edges, e ⊆ U)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
        innerCoefficient P.inner U x * (innerMass U x) ^ 3 := by
  rw [← edgePolynomial_three_eq_innerCoefficient_mul P.inner U hU x (fun d _ => hx d)]
  exact P.edgePolynomial_le M hcode hlinks hinner z x hz hx

/-- A sharp upper bound using the existing factorial-normalized Lagrangian. -/
theorem edgePolynomial_le_innerLagrangian (P : SaturatedPresentation S Data Components)
    (M : RootedModel Roots Data) (hcode : ∀ d, P.kind d ∈ S.codes.candidates M d)
    (hlinks : ∀ r, M.dataLink r ⊆ P.dataLink r) (hinner : M.dataTriples ⊆ P.inner.edges)
    (U : Finset Data) (hU : ∀ e ∈ P.inner.edges, e ⊆ U)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    M.toRGraph.edgePolynomial (Sum.elim z x) ≤
      S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
        (P.inner.lagrangian / 6) * (innerMass U x) ^ 3 := by
  apply le_trans (P.edgePolynomial_le_normalized M hcode hlinks hinner U hU z x hz hx)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (innerCoefficient_three_le_lagrangian P.inner U hU x (fun d _ => hx d))
    (pow_nonneg (innerMass_nonneg U x (fun d _ => hx d)) 3)

end TuranUniversality.StructuralThree.SaturatedPresentation
