module

public import TuranUniversality.StructuralThree.AmbiguousSubgraphDeletion
public import TuranUniversality.StructuralThree.PhysicalDeletionNormalization

@[expose] public section

/-! # Ambiguity removal on the original weighted graph

The input consists of the original physical vertex weights, without any
separate normalization assumption on the ambiguous side. Deletion changes
only weights on the same graph, preserves its missing edges and the complete
normalized declared inner weighting, and gives the logarithmic score gain
for either declared or ambiguous inner support.
The global deficit also covers the all-ambiguous boundary.
-/

namespace TuranUniversality.StructuralThree.AmbiguousModel

open scoped BigOperators
open Weighted AmbiguityDeletion PhysicalDeletionPolynomial

universe u v w t c a

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb] [Nonempty (Roots ⊕ Kinds)]
  {S : ScalarData Roots Kinds Modules}

/-- The deletion theorem for the original actual weights, including zero
ambiguous mass. Both endpoint scores use exactly the original graph. -/
theorem physical_ambiguity_deletion
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ j, 0 ≤ b j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, b j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card) (hU : DeclaredInnerSupport.Supported J ∨
      (∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb))
    (hJ : J.lagrangian ≤ 6 * u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))) :
    (∑ j, b j) < 1 ∧
      ProbabilityWeights (deletedWeights (Amb := Amb) z x (∑ j, b j)) ∧
      innerWeights DeclaredInnerSupport.vertices (deletedData (Amb := Amb) x (∑ j, b j)) =
        innerWeights DeclaredInnerSupport.vertices (Sum.elim x b) ∧
      -S.ambiguityGap * Real.log (1 - ∑ j, b j) ≤
        M.toRGraph.edgePolynomial (deletedWeights z x (∑ j, b j)) -
          M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b)) ∧
      S.ambiguityGap * (∑ j, b j) ≤ -S.ambiguityGap * Real.log (1 - ∑ j, b j) := by
  have hwlt := ambiguous_mass_lt_one_of_high_score P I J M ε L h
    hdecl hamb hlinks hinner z x b u hz hx hb hu hmass hI hJ hnear
  refine ⟨hwlt, deletedWeights_probability z x (∑ j, b j) hz hx hwlt hmass,
    declared_inner_weights_preserved x b (∑ j, b j) (ne_of_lt hwlt), ?_⟩
  have hw0 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  by_cases hw : (∑ j, b j) = 0
  · have hbzero (j : Amb) : b j = 0 := by
      apply le_antisymm _ (hb j)
      have hj := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)
      simpa only [hw] using hj
    simp only [hw, sub_zero, Real.log_one, mul_zero, deletedWeights_at_zero z x b hbzero,
      sub_self, le_refl, and_self]
  · have hwpos : 0 < ∑ j, b j := lt_of_le_of_ne hw0 (Ne.symm hw)
    have hsub := M.toRGraph_edges_mono _ (edges_subset P I J M hdecl hamb hlinks hinner)
    have hstart : subgraphScore M.toRGraph
        (AmbiguityDeletion.normalize z (∑ j, b j))
        (AmbiguityDeletion.normalize x (∑ j, b j)) (fun j => b j / (∑ i, b i)) (∑ j, b j) =
          M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b)) := by
      unfold subgraphScore
      rw [path_at_original z x b (∑ j, b j) hwpos hwlt]
    have hend : subgraphScore M.toRGraph
        (AmbiguityDeletion.normalize z (∑ j, b j))
        (AmbiguityDeletion.normalize x (∑ j, b j)) (fun j => b j / (∑ i, b i)) 0 =
          M.toRGraph.edgePolynomial (deletedWeights z x (∑ j, b j)) := by
      unfold subgraphScore
      rw [path_at_zero]
    have hdel := either_subgraph_ambiguity_deletion P I J M.toRGraph ε L h
      (AmbiguityDeletion.normalize z (∑ j, b j))
      (AmbiguityDeletion.normalize x (∑ j, b j)) (fun j => b j / (∑ i, b i)) u (∑ j, b j)
      hsub hU (normalize_nonneg z _ hz hwlt) (normalize_nonneg x _ hx hwlt)
      (fun j => div_nonneg (hb j) hw0) (normalize_mass z x _ hwlt hmass)
      (normalized_ambiguous_mass b hw) hI hJ hu0 hu hw0 hwlt (by rwa [hstart])
    rw [hstart, hend] at hdel
    exact hdel.2

/-- A valid upper bound on the deleted actual graph controls ambiguous mass
for every original weighting, including the all-ambiguous endpoint. -/
theorem physical_ambiguity_deficit
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u F : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ j, 0 ≤ b j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, b j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card) (hU : DeclaredInnerSupport.Supported J ∨
      (∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb))
    (hJ : J.lagrangian ≤ 6 * u) (hF : S.macroMaximum ≤ F)
    (hzero : M.toRGraph.edgePolynomial (deletedWeights z x (∑ j, b j)) ≤ F) :
    S.ambiguityPenalty * (∑ j, b j) ≤
      F - M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b)) := by
  have hw0 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  by_cases hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))
  · have hdel := physical_ambiguity_deletion P I J M ε L h
      hdecl hamb hlinks hinner z x b u hz hx hb hu0 hu hmass hI hU hJ hnear
    have hpen : S.ambiguityPenalty * (∑ j, b j) ≤ S.ambiguityGap * (∑ j, b j) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
    exact hpen.trans ((hdel.2.2.2.2.trans hdel.2.2.2.1).trans (sub_le_sub_right hzero _))
  · have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
    have hxsum : 0 ≤ ∑ d, x d := Finset.sum_nonneg fun d _ => hx d
    have hw1 : (∑ j, b j) ≤ 1 := by linarith
    have hpen : S.ambiguityPenalty * (∑ j, b j) ≤ S.ambiguityPenalty := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw1 (S.ambiguityPenalty_pos ε L h).le
    have hmin : S.ambiguityPenalty ≤ 1 / (Fintype.card Roots : ℝ) ^ 3 := min_le_right _ _
    linarith

/-- The raw mass-deficit estimate uses the actual uncompleted graph score. -/
theorem physical_ambiguity_mass_le_deficit
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u F : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ j, 0 ≤ b j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, b j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card) (hU : DeclaredInnerSupport.Supported J ∨
      (∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb))
    (hJ : J.lagrangian ≤ 6 * u) (hF : S.macroMaximum ≤ F)
    (hzero : M.toRGraph.edgePolynomial (deletedWeights z x (∑ j, b j)) ≤ F) :
    (∑ j, b j) ≤ (F - M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))) /
      S.ambiguityPenalty := by
  apply (le_div_iff₀ (S.ambiguityPenalty_pos ε L h)).mpr
  rw [mul_comm]
  exact physical_ambiguity_deficit P I J M ε L h hdecl hamb hlinks hinner
    z x b u F hz hx hb hu0 hu hmass hI hU hJ hF hzero

/-- A high-score maximizer on the actual graph has no ambiguous vertices
of positive weight; the deleted weighting is an admissible competitor. -/
theorem physical_ambiguity_zero_of_maximizer
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ j, 0 ≤ b j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, b j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card) (hU : DeclaredInnerSupport.Supported J ∨
      (∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb))
    (hJ : J.lagrangian ≤ 6 * u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b)))
    (hmax : ∀ p, ProbabilityWeights p → M.toRGraph.edgePolynomial p ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))) : ∀ j, b j = 0 := by
  have hdel := physical_ambiguity_deletion P I J M ε L h
    hdecl hamb hlinks hinner z x b u hz hx hb hu0 hu hmass hI hU hJ hnear
  have hgain := hdel.2.2.2.2.trans hdel.2.2.2.1
  have hopt := hmax _ hdel.2.1
  have hw0 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  have hd := S.ambiguityGap_pos ε L h
  have hwzero : (∑ j, b j) = 0 := by nlinarith
  intro j
  apply le_antisymm _ (hb j)
  have hj := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ j)
  simpa only [hwzero] using hj

end TuranUniversality.StructuralThree.AmbiguousModel
