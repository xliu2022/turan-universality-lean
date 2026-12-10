module

public import TuranUniversality.StructuralThree.EndpointPatternLegality
public import TuranUniversality.StructuralThree.RootedRandomReduction
public import TuranUniversality.StructuralThree.ProtectedPayloadGraph

@[expose] public section

/-! # The zero-inner-mass branch of protected reduction

If the entire inner endpoint set has zero mass, its vertices remain zero
through the finite unmarked reduction. Every inner edge therefore has zero
contribution at every leaf. We keep both actual graphs unchanged, so their
edge-positive legality is unchanged as well. The actual union polynomial
is preserved in expectation, and one reduced leaf has at least the original
score. This includes an empty inner graph and an empty endpoint set.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.EndpointUnmarkedReduction

open EndpointPatternLegality

universe u v w
variable {V : Type w} [DecidableEq V]

omit [DecidableEq V] in
/-- Nonnegative coordinates on a set of total mass zero vanish individually. -/
theorem zero_on_of_mass_zero (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : innerMass U x = 0) :
    ∀ v ∈ U, x v = 0 := by
  intro v hv
  apply le_antisymm _ (hx v hv)
  have hle : x v ≤ innerMass U x := Finset.single_le_sum hx hv
  simpa only [ha] using hle

/-- A three-graph supported on zero coordinates has zero actual polynomial. -/
theorem inner_score_zero (J : RGraph V 3) (U : Finset V)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ)
    (hzero : ∀ v ∈ U, x v = 0) : J.edgePolynomial x = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have hcard : 0 < e.card := by
    rw [J.uniform e he]
    decide
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  exact Finset.prod_eq_zero hv (hzero v (hJ e he hv))

section Finite

variable [Fintype V]

/-- The certificate's support restriction keeps all zero-mass endpoints
zero, including leaves with probability zero. -/
theorem certificate_zero_endpoints
    (G : RGraph V 3) (D U : Finset V) (c : V) (x : V → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (ha : innerMass U x = 0)
    (C : FiniteDecoratedReduction.Certificate G D c 0 x) :
    C.law.All (fun y => ∀ v ∈ U, y v = 0) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro y hy v hv
  exact (C.zero_stays_zero (zero_on_of_mass_zero x U hx ha v hv)).of_leaf hy

/-- For zero inner mass, the finite law preserves the actual union score
in expectation. This statement concerns the same two graphs at every leaf. -/
theorem certificate_expected_actual_score
    (G J : RGraph V 3) (D U : Finset V) (c : V)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (hind : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (ha : innerMass U x = 0)
    (C : FiniteDecoratedReduction.Certificate G D c 0 x) :
    C.law.expect (ProtectedPayloadGraph.union G J).edgePolynomial =
      (ProtectedPayloadGraph.union G J).edgePolynomial x := by
  have hzero := certificate_zero_endpoints G D U c x hx ha C
  calc
    _ = C.law.expect G.edgePolynomial := by
      apply FiniteLaw.expect_congr
      apply hzero.imp
      intro y hy
      rw [ProtectedPayloadGraph.actual_edgePolynomial G J U hind hJ,
        inner_score_zero J U hJ y hy, add_zero]
    _ = G.edgePolynomial x := C.mean_outer
    _ = (ProtectedPayloadGraph.union G J).edgePolynomial x := by
      rw [ProtectedPayloadGraph.actual_edgePolynomial G J U hind hJ,
        inner_score_zero J U hJ x (zero_on_of_mass_zero x U hx ha), add_zero]

end Finite

section Rooted

variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots] [Fintype Data]

/-- Zero protected mass needs no endpoint choice or cloning. The unchanged
actual graph has a legal reduced weighting with the same roots, zero mass
on every inner endpoint, and score at least the original score. -/
theorem exists_reduction
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hind : RandomClone.AtMostOne G (U.image Sum.inr))
    (ha : innerMass (U.image Sum.inr) x = 0)
    (hlegal : MixedLegal F M G J) :
    ∃ y : Roots ⊕ Data → ℝ,
      ProbabilityWeights y ∧
      FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices y ∧
      (∀ i : Roots, y (Sum.inl i) = x (Sum.inl i)) ∧
      (∀ v ∈ U.image Sum.inr, y v = 0) ∧
      MixedLegal F M G J ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union G J).edgePolynomial y := by
  classical
  have hpos : ∃ c : Roots ⊕ Data, 0 < x c := by
    by_contra h
    push Not at h
    have hsum : (∑ v, x v) ≤ 0 := Finset.sum_nonpos (fun v _ => h v)
    rw [hx.2] at hsum
    norm_num at hsum
  obtain ⟨c, _⟩ := hpos
  obtain ⟨C⟩ := FiniteDecoratedReduction.exists_certificate G
    RootedRandomReduction.dataVertices c (by norm_num : (0 : ℝ) ≤ 0) x hx
  obtain ⟨y, hy, hscore⟩ := C.law.exists_leaf_ge_expect
    (ProtectedPayloadGraph.union G J).edgePolynomial
  have hzero := certificate_zero_endpoints G RootedRandomReduction.dataVertices
    (U.image Sum.inr) c x (fun v _ => hx.1 v) ha C
  refine ⟨y, C.probability.of_leaf hy, C.reduced.of_leaf hy, ?_,
    hzero.of_leaf hy, hlegal, ?_⟩
  · intro i
    exact (C.outside.of_leaf hy) (Sum.inl i)
      (RootedRandomReduction.inl_not_mem_dataVertices i)
  · rw [certificate_expected_actual_score G J RootedRandomReduction.dataVertices
      (U.image Sum.inr) c hJ hind x (fun v _ => hx.1 v) ha C] at hscore
    exact hscore

end Rooted

end TuranUniversality.StructuralThree.EndpointUnmarkedReduction
