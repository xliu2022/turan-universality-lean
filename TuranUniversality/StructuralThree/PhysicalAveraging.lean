module

public import TuranUniversality.StructuralThree.PhysicalScore
public import TuranUniversality.StructuralThree.RootAveraging

@[expose] public section

/-! # Root averaging in the actual saturated three-graph

The physical graph keeps its original root and data vertices. Averaging the
root weights preserves every physical defect and the total one-root edge
contribution. It increases the actual edge polynomial, with a quantitative
variance gain, when every nonempty root block has at least eight vertices.
Consequently every actual maximizing weighting is constant on root blocks.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w t c

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

namespace SaturatedPresentation

variable {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

/-- The actual module defects depend only on their total root-block weights.
No sign assumption is needed for this identity. -/
theorem weightedDefect_averageRoots (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) :
    P.weightedDefect (S.averageRoots z) x = P.weightedDefect z x := by
  simp only [weightedDefect, S.moduleWeight_averageRoots]

/-- The total weight of actual one-root edges is preserved exactly. -/
theorem sum_dataLink_weight_averageRoots (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) :
    (∑ r, S.averageRoots z r * ∑ p ∈ P.dataLink r, ∏ d ∈ p, x d) =
      ∑ r, z r * ∑ p ∈ P.dataLink r, ∏ d ∈ p, x d := by
  rw [P.sum_dataLink_weight, P.sum_dataLink_weight,
    S.rootMass_averageRoots, S.correction_averageRoots, P.weightedDefect_averageRoots]

/-- The change in the actual edge polynomial is precisely the macro change;
the inner graph and physical defects cancel, for arbitrary signed weights. -/
theorem edgePolynomial_averageRoots_sub (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) :
    P.model.toRGraph.edgePolynomial (Sum.elim (S.averageRoots z) x) -
        P.model.toRGraph.edgePolynomial (Sum.elim z x) =
      S.phi (S.averageRoots z) ((typePartition P.kind).mass x) -
        S.phi z ((typePartition P.kind).mass x) := by
  rw [P.edgePolynomial, P.edgePolynomial, P.weightedDefect_averageRoots]
  ring

/-- Root averaging gains at least the mass-weighted within-block variance
in the actual graph. The type masses here are sums of actual data weights. -/
theorem edgePolynomial_le_averageRoots_defect
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) + S.averagingDefect z ≤
      P.model.toRGraph.edgePolynomial (Sum.elim (S.averageRoots z) x) := by
  have hroot := S.root_triples_le_averageRoots_defect z hz hsize
  have hcodes := Finset.sum_le_sum (s := Finset.univ) (fun A _ =>
    mul_le_mul_of_nonneg_right (S.codeCoefficient_le_averageRoots z A)
      (mass_nonneg P.kind x hx A))
  rw [P.edgePolynomial, P.edgePolynomial, P.weightedDefect_averageRoots]
  unfold ScalarData.phi
  rw [S.rootMass_averageRoots, S.correction_averageRoots]
  linarith

theorem edgePolynomial_le_averageRoots (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) ≤
      P.model.toRGraph.edgePolynomial (Sum.elim (S.averageRoots z) x) := by
  have h := P.edgePolynomial_le_averageRoots_defect z x hz hx hsize
  have hd := S.averagingDefect_nonneg z hz
  linarith

/-- Nonconstant nonnegative root weights give a strict improvement. Their
positive variance already forces positive mass in a nonconstant block. -/
theorem edgePolynomial_lt_averageRoots (P : SaturatedPresentation S Data Components)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hnot : ¬ S.BlockConstant z) :
    P.model.toRGraph.edgePolynomial (Sum.elim z x) <
      P.model.toRGraph.edgePolynomial (Sum.elim (S.averageRoots z) x) := by
  have h := P.edgePolynomial_le_averageRoots_defect z x hz hx hsize
  have hd := S.averagingDefect_pos z hz hnot
  linarith

/-- Even a maximum with the data weights fixed and only total root mass
constrained must have equal root weights in each actual block. -/
theorem blockConstant_of_edgePolynomial_maximizer
    (P : SaturatedPresentation S Data Components) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : ∀ z' : Roots → ℝ, (∀ r, 0 ≤ z' r) → rootMass z' = rootMass z →
      P.model.toRGraph.edgePolynomial (Sum.elim z' x) ≤
        P.model.toRGraph.edgePolynomial (Sum.elim z x)) : S.BlockConstant z := by
  by_contra hnot
  exact (not_lt_of_ge (hmax (S.averageRoots z) (S.averageRoots_nonneg z hz)
    (S.rootMass_averageRoots z))) (P.edgePolynomial_lt_averageRoots z x hz hx hsize hnot)

/-- Every maximum on the simplex of the original root and data carrier has
constant root weights on each block. Data vertices remain distinct. -/
theorem blockConstant_of_probability_maximizer
    (P : SaturatedPresentation S Data Components) (p : Roots ⊕ Data → ℝ)
    (hp : ProbabilityWeights p)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : ∀ p' : Roots ⊕ Data → ℝ, ProbabilityWeights p' →
      P.model.toRGraph.edgePolynomial p' ≤ P.model.toRGraph.edgePolynomial p) :
    S.BlockConstant (fun r => p (.inl r)) := by
  apply P.blockConstant_of_edgePolynomial_maximizer
    (fun r => p (.inl r)) (fun d => p (.inr d))
    (fun r => hp.1 _) (fun d => hp.1 _) hsize
  intro z' hz' hmass
  have hp' : ProbabilityWeights (Sum.elim z' (fun d => p (.inr d))) := by
    constructor
    · intro v
      cases v with
      | inl r => exact hz' r
      | inr d => exact hp.1 _
    · have hsum := hp.2
      rw [Fintype.sum_sum_type]
      change rootMass z' + (∑ d, p (.inr d)) = 1
      rw [hmass]
      simpa only [rootMass, Fintype.sum_sum_type] using hsum
  have hsplit : Sum.elim (fun r => p (.inl r)) (fun d => p (.inr d)) = p := by
    funext v
    cases v <;> rfl
  simpa only [hsplit] using hmax _ hp'

theorem blockConstant_of_lagrangian_maximizer
    (P : SaturatedPresentation S Data Components) (p : Roots ⊕ Data → ℝ)
    (hp : ProbabilityWeights p)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : (Nat.factorial 3 : ℝ) * P.model.toRGraph.edgePolynomial p =
      P.model.toRGraph.lagrangian) : S.BlockConstant (fun r => p (.inl r)) := by
  apply P.blockConstant_of_probability_maximizer p hp hsize
  intro p' hp'
  have h := P.model.toRGraph.normalizedPolynomial_le_lagrangian p' hp'
  rw [← hmax] at h
  norm_num at h
  linarith only [h]

/-- The genuine finite graph has a Lagrangian maximizer, and every such
maximizer satisfies the proved root-block symmetry. -/
theorem exists_blockConstant_lagrangian_maximizer [Nonempty (Roots ⊕ Data)]
    (P : SaturatedPresentation S Data Components)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    ∃ p : Roots ⊕ Data → ℝ, ProbabilityWeights p ∧
      S.BlockConstant (fun r => p (.inl r)) ∧
      (Nat.factorial 3 : ℝ) * P.model.toRGraph.edgePolynomial p =
        P.model.toRGraph.lagrangian := by
  obtain ⟨p, hp, hmax⟩ := P.model.toRGraph.exists_lagrangian_maximizer
  exact ⟨p, hp, P.blockConstant_of_lagrangian_maximizer p hp hsize hmax, hmax⟩

end SaturatedPresentation

end TuranUniversality.StructuralThree
