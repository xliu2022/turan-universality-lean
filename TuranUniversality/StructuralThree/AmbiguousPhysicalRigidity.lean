module

public import TuranUniversality.StructuralThree.AmbiguousMaximum
public import TuranUniversality.StructuralThree.AmbiguousInnerSupport
public import TuranUniversality.StructuralThree.AmbiguousScore
public import TuranUniversality.StructuralThree.SupportEdgeLoss

@[expose] public section

/-! # Actual physical rigidity after ambiguity removal

The exact score of a compatible actual graph is compared with the proved
scalar maximum. The resulting deficit simultaneously controls actual
physical defects, missing edges, and ambiguous mass. All carriers are
retained; edge equality is asserted only on the positive weight support.
-/

namespace TuranUniversality.StructuralThree.AmbiguousModel

open scoped BigOperators
open Weighted

universe u v w t c b

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb]
  {S : ScalarData Roots Kinds Modules}

omit [Fintype Roots] [DecidableEq Roots] [Fintype Declared] [DecidableEq Declared]
  [Fintype Amb] [DecidableEq Amb] in
private theorem joint_weights_nonneg (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j) :
    ∀ v, 0 ≤ Sum.elim z (Sum.elim x a) v := by
  intro v
  cases v with
  | inl r => exact hz r
  | inr d =>
    cases d with
    | inl d => exact hx d
    | inr j => exact ha j

/-- The true score plus all its actual losses lies below the scalar envelope
with a reward supported only on ambiguous vertices. -/
theorem edgePolynomial_add_fullDefect_le_cappedAmbiguousScore
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hq : 0 < Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (ha : ∀ j, 0 ≤ a j)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) + fullDefect P I J M z x a ≤
      S.cappedAmbiguousScore z ((typePartition P.kind).mass x) (∑ j, a j) u := by
  rw [edgePolynomial_eq_sub_fullDefect P I J M hdecl hamb hlinks hinner]
  have hc := S.ambiguousPhi_le_cappedPhi z ((typePartition P.kind).mass x) I a hq hz ha hI
  have hi := AmbiguousInnerSupport.edgePolynomial_le J hU x a u ha hJ
  unfold ScalarData.cappedAmbiguousScore
  linarith

variable [Nonempty (Roots ⊕ Kinds)]

/-- One actual score deficit controls both missing/physical defects and the
entire ambiguous mass, with the proved positive penalty coefficient. -/
theorem edgePolynomial_add_defect_penalty_le_macroMaximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) + fullDefect P I J M z x a +
      S.ambiguityPenalty * (∑ j, a j) ≤ S.macroMaximum := by
  have hc := edgePolynomial_add_fullDefect_le_cappedAmbiguousScore
    P I J M hdecl hamb hlinks hinner z x a u h.roots_pos hz ha hI hU hJ
  have hy := mass_nonneg P.kind x hx
  have hw : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hm : rootMass z + (typeMass ((typePartition P.kind).mass x) + ∑ j, a j) = 1 := by
    rw [typeMass_mass]
    exact hmass
  have hd := S.cappedAmbiguousScore_deficit ε L h z ((typePartition P.kind).mass x)
    (∑ j, a j) u hz hy hw hu0 hu hm
  linarith

/-- No compatible graph with inner payload supported on ambiguous vertices
can exceed the actual macro maximum under the explicit numerical thresholds. -/
theorem edgePolynomial_le_macroMaximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) ≤ S.macroMaximum := by
  have hb := edgePolynomial_add_defect_penalty_le_macroMaximum
    P I J M ε L h hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ
  have hF := fullDefect_nonneg P I J M z x a hz hx ha
  have hpen := S.ambiguityPenalty_pos ε L h
  have hw : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hprod := mul_nonneg hpen.le hw
  linarith

/-- Equality removes every ambiguous weight and all actual defects, while
the declared aggregate itself attains the genuine macro maximum. -/
theorem rigidity_of_eq_macroMaximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u)
    (hscore : M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) = S.macroMaximum) :
    (∀ j, a j = 0) ∧ fullDefect P I J M z x a = 0 ∧
      S.phi z ((typePartition P.kind).mass x) = S.macroMaximum ∧
      P.weightedDefect z x = 0 ∧ saturationLoss P I J M z x a = 0 := by
  have hb := edgePolynomial_add_defect_penalty_le_macroMaximum
    P I J M ε L h hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ
  have hFnonneg := fullDefect_nonneg P I J M z x a hz hx ha
  have hpen := S.ambiguityPenalty_pos ε L h
  have hw : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hpw : S.ambiguityPenalty * (∑ j, a j) ≤ 0 := by linarith
  have hwzero : (∑ j, a j) = 0 := by
    apply le_antisymm _ hw
    apply (mul_le_mul_iff_of_pos_left hpen).mp
    simpa only [mul_zero] using hpw
  have hFzero : fullDefect P I J M z x a = 0 := by
    apply le_antisymm _ hFnonneg
    rw [hscore, hwzero, mul_zero, add_zero] at hb
    linarith
  have hazero (j : Amb) : a j = 0 := by
    have hj := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ j)
    rw [hwzero] at hj
    exact le_antisymm hj (ha j)
  have hi := AmbiguousInnerSupport.edgePolynomial_eq_zero_of_mass_zero J hU x a ha hwzero
  have hphi : S.phi z ((typePartition P.kind).mass x) = S.macroMaximum := by
    have he := edgePolynomial_eq_sub_fullDefect P I J M hdecl hamb hlinks hinner z x a
    rw [hscore, hFzero, hi] at he
    simpa [ScalarData.ambiguousPhi, hazero] using he.symm
  have hweighted := P.weightedDefect_nonneg z x hz
  have hloss := saturationLoss_nonneg P I J M z x a hz hx ha
  have hsumloss : P.weightedDefect z x + saturationLoss P I J M z x a = 0 := by
    simpa [fullDefect, totalDefect, hazero] using hFzero
  exact ⟨hazero, hFzero, hphi, le_antisymm (by linarith) hweighted,
    le_antisymm (by linarith) hloss⟩

/-- At equality the actual graph and its completion agree on every edge
whose vertices all have strictly positive weight. Zero-weight vertices are retained. -/
theorem edges_agree_on_positive_support_of_eq
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u)
    (hscore : M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) = S.macroMaximum)
    (e : Finset (Roots ⊕ (Declared ⊕ Amb)))
    (hpos : ∀ v ∈ e, 0 < Sum.elim z (Sum.elim x a) v) :
    e ∈ (model P I J).toRGraph.edges ↔ e ∈ M.toRGraph.edges := by
  obtain ⟨_, _, _, _, hloss⟩ := rigidity_of_eq_macroMaximum
    P I J M ε L h hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ hscore
  exact RGraph.edges_agree_on_positive_support (model P I J).toRGraph M.toRGraph
    (M.toRGraph_edges_mono _ (edges_subset P I J M hdecl hamb hlinks hinner))
    (Sum.elim z (Sum.elim x a)) (joint_weights_nonneg z x a hz hx ha) hloss e hpos

/-- Missing allowed edges whose vertex weights are at least the cutoff
are quantitatively controlled by the genuine score deficit. -/
theorem heavy_missing_count_le_gap
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (((model P I J).toRGraph.heavyMissingEdges M.toRGraph
      (Sum.elim z (Sum.elim x a)) τ).card : ℝ) * τ ^ 3 ≤
        S.macroMaximum - M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) := by
  have hc := RGraph.heavy_missing_count_bound (model P I J).toRGraph M.toRGraph
    (Sum.elim z (Sum.elim x a)) τ (joint_weights_nonneg z x a hz hx ha) hτ
  change (((model P I J).toRGraph.heavyMissingEdges M.toRGraph
    (Sum.elim z (Sum.elim x a)) τ).card : ℝ) * τ ^ 3 ≤
      saturationLoss P I J M z x a at hc
  have hb := edgePolynomial_add_defect_penalty_le_macroMaximum
    P I J M ε L h hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ
  have ht := totalDefect_nonneg P z x a hz
  have hpen := S.ambiguityPenalty_pos ε L h
  have hw : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hprod := mul_nonneg hpen.le hw
  unfold fullDefect at hb
  linarith

end TuranUniversality.StructuralThree.AmbiguousModel
