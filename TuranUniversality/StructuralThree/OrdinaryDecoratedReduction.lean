module

public import TuranUniversality.StructuralThree.ProtectedReducedBridge
public import TuranUniversality.StructuralThree.RootedStrictComplete

@[expose] public section

/-! # Ordinary free graphs reach actual reduced decorated outer models

The output retains an actual hom-free inner graph and its original normalized
coefficient, separately from a covered coarse outer support. The supplied
finite grammar is retained in full, including any finite window rules.

No declaration or root-shadow coverage assumption is made on the ordinary
input. The normalization proves code completion, block completion, coverage
of positive coarse support and the ordinary inner coefficient bound. It does
not remove ambiguous candidate sets; doing so needs the separate numerical
ambiguity argument.
-/

namespace TuranUniversality.StructuralThree.OrdinaryDecoratedReduction

open scoped BigOperators
open DecodedGuardedPatterns DecodedPatternOperations RootedGraphSplit
  ProtectedReducedBridge PartialRootedPresentations

universe u v w t s
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

/-- Actual finite graphs and the output of the proved finite reduction.
The inner decoration is not replaced by a formal coefficient chosen later. -/
structure Result {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) where
  outerGraph : RGraph (Roots ⊕ Data) 3
  innerGraph : RGraph (Roots ⊕ Data) 3
  endpoints : Finset Data
  decorationWeights : Roots ⊕ Data → ℝ
  decoration_probability : ProbabilityWeights decorationWeights
  model : DecodedModelNormalization.IsModel P E payload block L
    outerGraph innerGraph endpoints
  code_fixed : ActualCodeCompletion.graph E outerGraph = outerGraph
  block_fixed : RootBlockUnion.graph block outerGraph = outerGraph
  terminal : Terminal outerGraph endpoints decorationWeights

namespace Result

variable {n : ℕ} {P : RGraph (Fin n) 3}
  {E : Kind → Finset (Finset Roots)} {payload : Kind} {block : Roots → Block}
  {L : Finset (Pattern Kind Block)}

noncomputable def coefficient (R : Result (Data := Data) P E payload block L) : ℝ :=
  innerCoefficient R.innerGraph (R.endpoints.image Sum.inr) R.decorationWeights

noncomputable def score (R : Result (Data := Data) P E payload block L) : ℝ :=
  R.terminal.score R.coefficient

theorem coefficient_nonneg (R : Result (Data := Data) P E payload block L) :
    0 ≤ R.coefficient :=
  innerCoefficient_nonneg R.innerGraph _ R.decorationWeights
    (fun v _ => R.decoration_probability.1 v)

theorem coefficient_le_density (R : Result (Data := Data) P E payload block L) :
    R.coefficient ≤ turanDensity P / 6 :=
  innerCoefficient_le_density P R.innerGraph R.endpoints R.model.endpoint.inner_edges
    R.model.endpoint.inner_free R.decorationWeights R.decoration_probability.1

theorem covered (R : Result (Data := Data) P E payload block L) :
    DecodedMatchingExtraction.Covered R.outerGraph (dataSupport R.terminal.weights) :=
  R.terminal.covered R.model.endpoint.outer

/-- The stronger compiled family, not merely a sublist of local rules,
is still avoided by the actual normalized outer graph. -/
theorem outer_free (R : Result (Data := Data) P E payload block L)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedGraphPatterns.Free (RootedStrictComplete.rootedFamily P E payload block L)
      R.outerGraph := by
  have hm := (RootedStrictComplete.semantic_iff P E payload block L
    R.outerGraph R.innerGraph R.endpoints).mpr R.model
  have hf := (RootedCompleteCompiler.model_iff_union P E payload block
    (RootedStrictComplete.separated L) R.outerGraph R.innerGraph R.endpoints
    R.model.endpoint.endpoint_eq R.model.endpoint.outer
    (RootedStrictComplete.positive_separated L hpos)).mpr hm
  exact RootedGraphPatterns.free_of_subgraph _ R.outerGraph
    (ProtectedPayloadGraph.union R.outerGraph R.innerGraph) Finset.subset_union_left hf

/-- Every resulting decorated score is realized by a genuine finite
rooted graph. In the active branch the whole fixed inner graph is expanded
at its original normalized weights; it is not collapsed to a hyperedge. -/
theorem realized_score (R : Result (Data := Data) P E payload block L)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    ∃ (H : RGraph (Roots ⊕ Data) 3) (z : Roots ⊕ Data → ℝ),
      RootedGraphPatterns.Free (RootedStrictComplete.rootedFamily P E payload block L) H ∧
      ProbabilityWeights z ∧ H.edgePolynomial z = R.score := by
  cases hp : R.terminal.active with
  | none =>
    exact ⟨R.outerGraph, R.terminal.weights, R.outer_free hpos, R.terminal.probability,
      by simp only [score, Terminal.score, hp, add_zero]⟩
  | some p =>
    by_cases ha : innerMass (R.endpoints.image Sum.inr) R.decorationWeights = 0
    · have hzero : R.coefficient = 0 :=
        innerCoefficient_eq_zero_of_innerMass_zero R.innerGraph _ R.model.endpoint.inner_edges
          R.decorationWeights (fun v _ => R.decoration_probability.1 v) (by decide) ha
      exact ⟨R.outerGraph, R.terminal.weights, R.outer_free hpos, R.terminal.probability,
        by simp only [score, Terminal.score, hp, hzero, zero_mul, add_zero]⟩
    · have hpU := R.terminal.active_mem p hp
      have hsingle : ∀ v ∈ R.endpoints.image Sum.inr, v ≠ Sum.inr p →
          R.terminal.weights v = 0 := by
        intro v hv hne
        obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp hv
        apply R.terminal.single_endpoint a haU
        intro heq
        have hap : p = a := Option.some.inj (hp.symm.trans heq)
        exact hne (congrArg Sum.inr hap.symm)
      let z := ProtectedWeightExpansion.weights R.decorationWeights
        (R.endpoints.image Sum.inr) (Sum.inr p) R.terminal.weights
      have hz : ProbabilityWeights z := ProtectedWeightExpansion.probability
        R.decorationWeights (R.endpoints.image Sum.inr) (Sum.inr p) R.terminal.weights
        (Finset.mem_image.mpr ⟨p, hpU, rfl⟩) ha
        (fun v _ => R.decoration_probability.1 v) R.terminal.probability hsingle
      have hm := R.model.clone p hpU
      have hsem := (RootedStrictComplete.semantic_iff P E payload block L
        _ R.innerGraph R.endpoints).mpr hm
      have hf := (RootedCompleteCompiler.model_iff_union P E payload block
        (RootedStrictComplete.separated L) _ R.innerGraph R.endpoints
        hm.endpoint.endpoint_eq hm.endpoint.outer
        (RootedStrictComplete.positive_separated L hpos)).mpr hsem
      refine ⟨ProtectedPayloadGraph.union
        (GuardedRootClone.graph R.outerGraph R.endpoints p) R.innerGraph, z, hf, hz, ?_⟩
      have heq := ProtectedTerminalExpansion.actual_score R.outerGraph R.innerGraph
        R.decorationWeights R.terminal.weights R.endpoints p hpU ha
        R.model.endpoint.inner_edges hsingle
      simpa only [z, score, Terminal.score, hp, coefficient,
        ProtectedRandomReduction.terminalScore, DecoratedMerge.score] using heq

/-- The ordinary family also bounds every realized reduced decorated
score. Together with the forward reduction this gives an exact bridge. -/
theorem score_le_density (R : Result (Data := Data) P E payload block L)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    6 * R.score ≤ familyTuranDensity
      (RootedStrictComplete.ordinaryFamily P E payload block L) := by
  obtain ⟨H, z, hf, hz, hscore⟩ := R.realized_score hpos
  have hcan := RootedCanonicalPresentation.canonical_of_rooted_free
    (RootedStrictComplete.rootedFamily P E payload block L) H hf
  have hhom : familyHomFree (RootedStrictComplete.ordinaryFamily P E payload block L) H :=
    RootedCanonicalFamily.canonical_familyHomFree _ _ H hcan
  have hbound := familyTuranDensity_lower_of_homFree _ H hhom z hz
  norm_num [Nat.factorial, hscore] at hbound
  exact hbound

theorem active_payload_compatible (R : Result (Data := Data) P E payload block L)
    (p : Data) (hp : R.terminal.active = some p) :
    GuardedRootCode.CodeCompatible E R.outerGraph p payload :=
  R.model.endpoint.endpoint_compatible p (R.terminal.active_mem p hp)

/-- Once the separate ambiguity argument declares the active position,
its declared type is forced to be the payload type by the endpoint rules. -/
theorem active_declared_payload (R : Result (Data := Data) P E payload block L)
    (p : Data) (hp : R.terminal.active = some p) (A : Kind)
    (hdecl : GuardedRootCode.candidates E R.outerGraph p = {A}) :
    GuardedRootCode.candidates E R.outerGraph p = {payload} := by
  have hmem : payload ∈ GuardedRootCode.candidates E R.outerGraph p := by
    simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and]
      using R.active_payload_compatible p hp
  have heq : payload = A := by simpa only [hdecl, Finset.mem_singleton] using hmem
  simpa only [heq] using hdecl

end Result

/-- Completion and the actual finite law construct this result from any
legal rooted presentation, including zero inner mass and empty data support. -/
theorem exists_result_of_model {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    ∃ R : Result (Data := Data) P E payload block L,
      R.outerGraph = normalize E block G ∧ R.innerGraph = J ∧ R.endpoints = U ∧
      R.decorationWeights = x ∧
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤ R.score := by
  obtain ⟨T, hT⟩ := exists_normalized_terminal P E payload block L G J U h x hx
  let R : Result (Data := Data) P E payload block L := {
    outerGraph := normalize E block G
    innerGraph := J
    endpoints := U
    decorationWeights := x
    decoration_probability := hx
    model := h.normalize
    code_fixed := normalize_code_fixed E block G
    block_fixed := normalize_block_fixed E block G
    terminal := T }
  exact ⟨R, rfl, rfl, rfl, rfl, hT⟩

variable {V : Type s} [Fintype V] [DecidableEq V]

/-- An arbitrary ordinary free weighted graph, not assumed canonical,
has a score-dominating reduced decorated model of the full supplied grammar.
Its ordinary quotient order is bounded by the original vertex count. -/
theorem exists_result_of_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G : RGraph V 3)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (hfree : familyFree (RootedStrictComplete.ordinaryFamily P E payload block L) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ (D : FiniteGraph 3) (μ : Rooting Roots (Fin D.1))
      (R : Result (Data := PartialRootedPresentations.Data μ) P E payload block L),
      D.1 ≤ Fintype.card V ∧ G.edgePolynomial x ≤ R.score := by
  obtain ⟨D, μ, H, y, hD, _, _, hN, _, hscore⟩ :=
    RootedFreeReduction.exists_normalized_reduced P E payload block
      (RootedStrictComplete.separated L) G
      (RootedStrictComplete.positive_separated L hpos) hfree x hx
  have hm := (RootedStrictComplete.model_iff P E payload block L H hpos).mp hN.1
  obtain ⟨R, _, _, _, _, hR⟩ := exists_result_of_model P E payload block L
    (outer H) (inner H) (endpointData H) hm y hN.2.2.2.1
  refine ⟨D, μ, R, hD, hscore.trans ?_⟩
  simpa only [union_parts] using hR

/-- Strict excess of the actual ordinary density yields a finite reduced
decorated model with the same excess. No covered or declared input is assumed. -/
theorem exists_result_of_lt_density {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (b : ℝ) (hb : 0 ≤ b)
    (hgain : 6 * b < familyTuranDensity
      (RootedStrictComplete.ordinaryFamily P E payload block L)) :
    ∃ (m : ℕ) (R : Result (Data := Fin m) P E payload block L), b < R.score := by
  obtain ⟨m, H, x, hm, hx, hscore⟩ :=
    (RootedStrictComplete.lt_density_iff P E payload block L hpos b hb).mp hgain
  obtain ⟨R, _, _, _, _, hR⟩ := exists_result_of_model P E payload block L
    (outer H) (inner H) (endpointData H) hm x hx
  refine ⟨m, R, hscore.trans_le ?_⟩
  simpa only [union_parts] using hR

/-- Exact ordinary density excess is equivalent to excess in the actual
reduced decorated models, with the whole inner graph retained. -/
theorem lt_density_iff_result {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q)
    (b : ℝ) (hb : 0 ≤ b) :
    6 * b < familyTuranDensity (RootedStrictComplete.ordinaryFamily P E payload block L) ↔
      ∃ (m : ℕ) (R : Result (Data := Fin m) P E payload block L), b < R.score := by
  constructor
  · exact exists_result_of_lt_density P E payload block L hpos b hb
  · rintro ⟨m, R, hR⟩
    exact (mul_lt_mul_of_pos_left hR (by norm_num : (0 : ℝ) < 6)).trans_le
      (R.score_le_density hpos)

end TuranUniversality.StructuralThree.OrdinaryDecoratedReduction
