module

public import TuranUniversality.StructuralThree.GuardedCloneExpectation
public import TuranUniversality.StructuralThree.ProtectedWeightExpansion

@[expose] public section

/-! # Actual legal graphs at the leaves of protected random reduction

A reducer leaf carries one coarse endpoint and a weight vector. This module
replaces that formal decoration by the same actual inner graph, with its
original normalized endpoint weights, and the literal cloned outer graph.
The resulting probability weighting has exactly the coarse terminal score.
Legality is proved for the finite positive mixed grammar already defined in
this project; instantiating all concrete causal and phase patterns is a
separate obligation.

When cleaning is used, the fixed payload is the cleaned graph and its own
endpoint normalization. Cleaning preserves the original polynomial at `x`,
but its endpoint mass and normalized coefficient can differ from the
uncleaned graph's values.
-/

namespace TuranUniversality.StructuralThree.ProtectedTerminalExpansion

open TuranUniversality.Density

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]
  [Fintype Roots] [Fintype Data]

/-- The actual collapse sends the expanded weights back to the coarse leaf. -/
theorem pushforward_weights
    (x y : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hp : picked ∈ U) (ha : innerMass (U.image Sum.inr) x ≠ 0)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0) :
    pushforwardWeight (GuardedRootClone.collapse U picked)
      (ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr picked) y) = y := by
  rw [GuardedFiberWeights.pushforward_eq_cloneWeights _ U picked hp]
  exact ProtectedWeightExpansion.pooled_eq x (U.image Sum.inr) (Sum.inr picked) y
    (Finset.mem_image.mpr ⟨picked, hp, rfl⟩) ha hsingle

/-- The expanded literal outer graph realizes the coarse outer polynomial. -/
theorem outer_score
    (G : RGraph (Roots ⊕ Data) 3)
    (x y : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hp : picked ∈ U) (ha : innerMass (U.image Sum.inr) x ≠ 0)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0) :
    (GuardedRootClone.graph G U picked).edgePolynomial
      (ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr picked) y) =
        G.edgePolynomial y := by
  rw [GuardedRowCloneScore.cloned_outer_score_pushforward,
    pushforward_weights x y U picked hp ha hsingle]

/-- The actual union graph has exactly the terminal decorated score,
including the case in which the active mass has become zero. -/
theorem actual_score
    (G J : RGraph (Roots ⊕ Data) 3)
    (x y : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hp : picked ∈ U) (ha : innerMass (U.image Sum.inr) x ≠ 0)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0) :
    (ProtectedPayloadGraph.union (GuardedRootClone.graph G U picked) J).edgePolynomial
      (ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr picked) y) =
        ProtectedRandomReduction.terminalScore G
          (innerCoefficient J (U.image Sum.inr) x) (Sum.inr picked, y) := by
  rw [ProtectedPayloadGraph.actual_edgePolynomial _ J (U.image Sum.inr)
    (GuardedRootClone.graph_atMostOne G U picked) hJ]
  rw [outer_score G x y U picked hp ha hsingle,
    ProtectedWeightExpansion.inner_score J x (U.image Sum.inr) (Sum.inr picked) y hJ]
  rfl

/-- Restoring the full payload cannot create a positive forbidden witness:
its positive support is contained in the original support where cloning
has already been proved legal. -/
theorem positive_mixed_legal
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x y : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (hy : ∀ v, 0 ≤ y v)
    (hsupport : ∀ v, 0 < y v → 0 < x v)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : HasPositiveInnerEdge J x (Sum.inr picked))
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M (GuardedRootClone.graph G U picked) J
      (ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr picked) y) := by
  apply PositiveMixedLegal.of_support_subset F M
    (GuardedRootClone.graph G U picked) J x _
  · exact ProtectedWeightExpansion.positive_support x (U.image Sum.inr)
      (Sum.inr picked) y ha hy hsupport
  · exact PositiveMixedLegal.clone F M G J x U picked hJ hp hlegal

/-- Every coarse leaf has an actual expanded probability graph with the
same score. Positive private partners and grammar legality are proved for
the expanded weights, not merely for the initially selected endpoint. -/
theorem certificate_actual_terminals
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (D : Finset (Roots ⊕ Data)) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hpositive : ∀ p ∈ U, HasPositiveInnerEdge J x (Sum.inr p))
    (hlegal : PositiveMixedLegal F M G J x)
    (C : ProtectedRandomReduction.Certificate G D (U.image Sum.inr)
      (innerCoefficient J (U.image Sum.inr) x) x) :
    C.law.All (fun s =>
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) s.1 s.2
      ∃ p ∈ U, s.1 = Sum.inr p ∧ ProbabilityWeights z ∧
        PositiveMixedLegal F M (GuardedRootClone.graph G U p) J z ∧
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z =
          ProtectedRandomReduction.terminalScore G
            (innerCoefficient J (U.image Sum.inr) x) s) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  rintro ⟨c, y⟩ hs
  have horigin := C.origin.of_leaf hs
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp horigin.1
  have hy := C.probability.of_leaf hs
  have hsingle := C.single_endpoint.of_leaf hs
  have hsupport : ∀ v, 0 < y v → 0 < x v := by
    intro v hv
    exact (RandomMerge.mem_positiveSupport x v).mp
      ((C.support_subset.of_leaf hs) ((RandomMerge.mem_positiveSupport y v).mpr hv))
  refine ⟨p, hp, rfl, ?_, ?_, ?_⟩
  · exact ProtectedWeightExpansion.probability x (U.image Sum.inr) (Sum.inr p) y
      (Finset.mem_image.mpr ⟨p, hp, rfl⟩) (ne_of_gt ha) (fun v _ => hx.1 v)
      hy hsingle
  · exact positive_mixed_legal F M G J x y U p ha hy.1 hsupport hJ
      (hpositive p hp) hlegal
  · exact actual_score G J x y U p hp (ne_of_gt ha) hJ hsingle

/-- An analytic upper bound is needed only for the actual legal expanded
terminals. No bound on arbitrary illegal coarse weight vectors is assumed. -/
theorem expected_score_le_of_actual_bound
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (D : Finset (Roots ⊕ Data)) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hpositive : ∀ p ∈ U, HasPositiveInnerEdge J x (Sum.inr p))
    (hlegal : PositiveMixedLegal F M G J x)
    (C : ProtectedRandomReduction.Certificate G D (U.image Sum.inr)
      (innerCoefficient J (U.image Sum.inr) x) x)
    (B : ℝ)
    (hB : ∀ p ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y →
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr p) y
      ProbabilityWeights z →
      PositiveMixedLegal F M (GuardedRootClone.graph G U p) J z →
      (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z ≤ B) :
    C.law.expect (ProtectedRandomReduction.terminalScore G
      (innerCoefficient J (U.image Sum.inr) x)) ≤ B := by
  apply FiniteLaw.expect_le
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro s hs
  obtain ⟨p, hp, hc, hz, hleg, hscore⟩ :=
    (certificate_actual_terminals F M G J D U x hx ha hJ hpositive hlegal C).of_leaf hs
  have hbound := hB p hp s.2 (C.probability.of_leaf hs) (C.reduced.of_leaf hs)
  rw [hc] at hz hleg hscore
  exact hscore.symm.trans_le (hbound hz hleg)

/-- One actual legal expanded graph has at least the original score, and
its coarse weight vector is reduced. The inner graph is unchanged. -/
theorem exists_actual_legal_reduction
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (D : Finset (Roots ⊕ Data)) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hG : RandomClone.AtMostOne G (U.image Sum.inr))
    (hUD : U.image Sum.inr ⊆ D)
    (hpositive : ∀ p ∈ U, HasPositiveInnerEdge J x (Sum.inr p))
    (hlegal : PositiveMixedLegal F M G J x) :
    ∃ p ∈ U, ∃ y : Roots ⊕ Data → ℝ,
      ProbabilityWeights y ∧ FiniteDecoratedReduction.Reduced G D y ∧
      (∀ v ∈ U.image Sum.inr, v ≠ Sum.inr p → y v = 0) ∧
      let z := ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr p) y
      ProbabilityWeights z ∧
      PositiveMixedLegal F M (GuardedRootClone.graph G U p) J z ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G U p) J).edgePolynomial z := by
  obtain ⟨C, hinit⟩ := ProtectedRandomReduction.exists_certificate_with_inner
    G J D (U.image Sum.inr) hUD hG hJ x hx ha
  obtain ⟨s, hs, hge⟩ := C.law.exists_leaf_ge_expect
    (ProtectedRandomReduction.terminalScore G (innerCoefficient J (U.image Sum.inr) x))
  obtain ⟨p, hp, hc, hz, hleg, hscore⟩ :=
    (certificate_actual_terminals F M G J D U x hx ha hJ hpositive hlegal C).of_leaf hs
  have hsingle := C.single_endpoint.of_leaf hs
  rw [hc] at hz hleg hscore hsingle
  exact ⟨p, hp, s.2, C.probability.of_leaf hs, C.reduced.of_leaf hs,
    hsingle, hz, hleg, hinit.trans (hge.trans_eq hscore.symm)⟩

/-- For the auxiliary weighted-positive grammar, cleaning derives all
private-partner premises. The comparison starts with the uncleaned actual
score, while the restored payload uses the cleaned graph's normalization. -/
theorem exists_cleaned_actual_legal_reduction
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (D : Finset (Roots ⊕ Data)) (U : Finset Data)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hG : RandomClone.AtMostOne G (U.image Sum.inr))
    (hUD : U.image Sum.inr ⊆ D)
    (hP : 0 < J.edgePolynomial x)
    (hlegal : PositiveMixedLegal F M G J x) :
    let K := PositiveInnerCleaning.graph J x
    let W := PositiveDataEndpointSet.endpoints J x
    ∃ p ∈ W, ∃ y : Roots ⊕ Data → ℝ,
      ProbabilityWeights y ∧ FiniteDecoratedReduction.Reduced G D y ∧
      (∀ v ∈ W.image Sum.inr, v ≠ Sum.inr p → y v = 0) ∧
      let z := ProtectedWeightExpansion.weights x (W.image Sum.inr) (Sum.inr p) y
      ProbabilityWeights z ∧
      PositiveMixedLegal F M (GuardedRootClone.graph G W p) K z ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        (ProtectedPayloadGraph.union (GuardedRootClone.graph G W p) K).edgePolynomial z := by
  let K := PositiveInnerCleaning.graph J x
  let W := PositiveDataEndpointSet.endpoints J x
  have hW : W.image Sum.inr = InnerEndpoints.endpoints K :=
    PositiveDataEndpointSet.image_endpoints J x U hJ
  have hWU : (W.image Sum.inr : Finset (Roots ⊕ Data)) ⊆ U.image Sum.inr :=
    Finset.image_mono Sum.inr (PositiveDataEndpointSet.subset_original J x U hJ)
  have hGW : RandomClone.AtMostOne G (W.image Sum.inr) := by
    intro e he a hae ha b hbe hb
    exact hG e he a hae (hWU ha) b hbe (hWU hb)
  have hK : ∀ e ∈ K.edges, e ⊆ W.image Sum.inr :=
    PositiveDataEndpointSet.cleaned_edge_subset J x U hJ
  have hKP : 0 < K.edgePolynomial x := by
    change 0 < (PositiveInnerCleaning.graph J x).edgePolynomial x
    rw [PositiveInnerCleaning.edgePolynomial_eq J x hx.1]
    exact hP
  have ha : 0 < innerMass (W.image Sum.inr) x := by
    rw [hW]
    exact InnerEndpoints.mass_pos_of_polynomial_pos K x
      (fun v _ => hx.1 v) (by decide) hKP
  have hpositive : ∀ p ∈ W, HasPositiveInnerEdge K x (Sum.inr p) := by
    intro p hp
    obtain ⟨e, he, hpe, hweight⟩ :=
      (PositiveDataEndpointSet.mem_endpoints_iff J x p).mp hp
    exact ⟨e, (PositiveInnerCleaning.mem_graph J x e).mpr ⟨he, hweight⟩,
      hpe, hweight⟩
  obtain ⟨p, hp, y, hy, hred, hsingle, hz, hleg, hscore⟩ :=
    exists_actual_legal_reduction F M G K D W x hx ha hK hGW (hWU.trans hUD)
      hpositive (PositiveMixedLegal.clean F M G J x hlegal)
  refine ⟨p, hp, y, hy, hred, hsingle, hz, hleg, ?_⟩
  calc
    (ProtectedPayloadGraph.union G J).edgePolynomial x =
        (ProtectedPayloadGraph.union G K).edgePolynomial x := by
      rw [ProtectedPayloadGraph.actual_edgePolynomial G J (U.image Sum.inr) hG hJ,
        ProtectedPayloadGraph.actual_edgePolynomial G K (W.image Sum.inr) hGW hK]
      exact congrArg (fun a => G.edgePolynomial x + a)
        (PositiveInnerCleaning.edgePolynomial_eq J x hx.1).symm
    _ ≤ _ := hscore

end TuranUniversality.StructuralThree.ProtectedTerminalExpansion
