module

public import TuranUniversality.StructuralThree.OrdinaryCoefficientUpgrade
public import TuranUniversality.StructuralThree.ClockedRawPositiveInner
public import TuranUniversality.StructuralThree.ProtectedActiveRigidity

@[expose] public section

/-! # Active-first rigidity for the actual clocked family

The terminal upper bound at the genuine inner density is proved from
actual declaration normalization.  The finite active-first algorithm
therefore controls the original normalized inner coefficient and the
original endpoint/exterior nonneighbor mass by the original score deficit.
No covered or declared hypothesis is imposed on the original graph.
-/

namespace TuranUniversality.StructuralThree.ClockedActiveRigidity

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction ProtectedReducedBridge
  ProtectedActiveNonneighbors

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ)
  (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "Pβ" => decodeGraph (forbiddenCompiler β)
local notation "ℓ" => ClockedCompletedUpper.innerCoefficient β

abbrev ActualResult := Result (Data := Data) Pβ E (payload term) p.scalar.rootBlock
  (StructuralWindowCompiler.family term init seed rules)

include hmacro hbound in
/-- The actual declaration argument is valid at every coefficient up to
the true inner supremum, without choosing a finite graph that attains it. -/
theorem result_score_le_at_coefficient (R : ActualResult p β (Data := Data)) (κ : ℝ) (hκ : κ ≤ ℓ) :
    R.terminal.score κ ≤ F := by
  by_cases hgain : p.scalar.macroMaximum < R.terminal.score κ
  · obtain ⟨z, x, a, hp, _, _, hdecl, hs⟩ :=
      OrdinaryCoefficientUpgrade.exists_fully_declared term init seed Pβ p.scalar rules R p.modules
        OrdinaryConcreteDeclaredReduction.epsilon (2 * p.moduleHalf) p.thresholds.ambiguity
        κ ConcreteInnerGap.uniformUpper ConcreteInnerGap.uniformUpper_bounds.1.le
        OrdinaryConcreteDeclaredReduction.uniformUpper_le (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) hgain
    exact hs.trans (hbound _
      (OrdinaryDeclaredReduction.graph _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_isOuter _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_free _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_covered _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.declaredKind _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_declared _ _ _ _ _ _ R)
      z x a hp hdecl κ hκ)
  · exact (le_of_not_gt hgain).trans hmacro

variable (H : RGraph (p.Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

local notation "G" => ClockedRawLaw.outerGraph p H
local notation "U" => Finset.image Sum.inr (endpointData H)
local notation "D" => (RootedRandomReduction.dataVertices : Finset (p.Roots ⊕ Data))

include hH in
omit [Fintype Data] in
theorem model : DecodedModelNormalization.IsModel Pβ E (payload term) p.scalar.rootBlock
    (StructuralWindowCompiler.family term init seed rules) (outer H) (inner H) (endpointData H) :=
  (StructuralWindowCompiler.model_iff term init seed Pβ E p.scalar.rootBlock rules H).mp hH

include hH in
theorem normalized_outer_free : RootedGraphPatterns.Free (p.rootedFamily β) (G) := by
  have hm := (model p β H hH).normalize
  have hs := (RootedStrictComplete.semantic_iff Pβ E (payload term) p.scalar.rootBlock
    (StructuralWindowCompiler.family term init seed rules) (G) (inner H) (endpointData H)).mpr hm
  have hf := (RootedCompleteCompiler.model_iff_union Pβ E (payload term) p.scalar.rootBlock
    (RootedStrictComplete.separated (StructuralWindowCompiler.family term init seed rules))
    (G) (inner H) (endpointData H) hm.endpoint.endpoint_eq hm.endpoint.outer
    (RootedStrictComplete.positive_separated _ (StructuralWindowCompiler.positive term init seed rules))).mpr hs
  exact RootedGraphPatterns.free_of_subgraph _ (G)
    (ProtectedPayloadGraph.union (G) (inner H)) Finset.subset_union_left hf

include hH in
theorem reduced_single_endpoint (y : p.Roots ⊕ Data → ℝ) (hy : ProbabilityWeights y)
    (hred : FiniteDecoratedReduction.Reduced (G) (D) y)
    (a : Data) (ha : a ∈ endpointData H) (hpos : 0 < y (.inr a)) :
    ∀ b ∈ endpointData H, a ≠ b → y (.inr b) = 0 := by
  intro b hb hne
  by_contra hn
  have hpb : 0 < y (.inr b) := lt_of_le_of_ne (hy.1 _) (Ne.symm hn)
  have hc := (RootedRandomReduction.reduced_iff_shadow (G) (model p β H hH).normalize.endpoint.outer y).mp hred
  exact (model p β H hH).normalize.endpoint.shadow_independent a ha b hb hne (hc a b hpos hpb hne)

noncomputable def resultAt (y : p.Roots ⊕ Data → ℝ) (hy : ProbabilityWeights y)
    (hred : FiniteDecoratedReduction.Reduced (G) (D) y)
    (a : Data) (ha : a ∈ endpointData H) (hpos : 0 < y (.inr a)) : ActualResult p β (Data := Data) where
  outerGraph := G
  innerGraph := inner H
  endpoints := endpointData H
  decorationWeights := y
  decoration_probability := hy
  model := (model p β H hH).normalize
  code_fixed := DecodedPatternOperations.normalize_code_fixed _ _ _
  block_fixed := DecodedPatternOperations.normalize_block_fixed _ _ _
  terminal := {
    weights := y
    active := some a
    probability := hy
    reduced := hred
    roots_fixed := fun _ => rfl
    active_mem := by intro b hb; cases hb; exact ha
    single_endpoint := by
      intro b hb hne
      exact reduced_single_endpoint p β H hH y hy hred a ha hpos b hb
        (fun heq => hne (congrArg some heq)) }

include hmacro hbound hH in
/-- This is the genuine terminal bound required by the active-first
algorithm.  The marked endpoint may have zero weight. -/
theorem all_reduced_marked_le :
    ∀ a ∈ U, ∀ y, ProbabilityWeights y → FiniteDecoratedReduction.Reduced (G) (D) y →
      DecoratedMerge.score (G) a ℓ y ≤ F := by
  intro a ha y hy hred
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  by_cases hpos : 0 < y (.inr a₀)
  · exact result_score_le_at_coefficient p β F hmacro hbound
      (resultAt p β H hH y hy hred a₀ ha₀ hpos) ℓ le_rfl
  · have hz : y (.inr a₀) = 0 := le_antisymm (not_lt.mp hpos) (hy.1 _)
    have hb := ClockedGlobalUpper.rooted_score_le p β F hmacro hbound
      (G) (normalized_outer_free p β H hH) y hy
    simpa only [DecoratedMerge.score, hz, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] using hb

include hmacro hbound hH in
theorem coefficient_and_nonneighbor_deficit
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass U x) :
    ℓ - ClockedRawLaw.actualCoefficient p H x ≤ (F - H.edgePolynomial x) / (innerMass U x)^3 ∧
    weightedNonadjacency (G) (D) U x ≤ (F - H.edgePolynomial x) / (2 * ℓ * innerMass U x) := by
  have hm := model p β H hH
  have hUD : U ⊆ D := by
    intro a ha
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    exact RootedRandomReduction.inr_mem_dataVertices a
  have hκ : ClockedRawLaw.actualCoefficient p H x ≤ ℓ :=
    ProtectedReducedBridge.innerCoefficient_le_density Pβ (inner H) (endpointData H)
      hm.endpoint.inner_edges hm.endpoint.inner_free x hx.1
  have h := ProtectedActiveRigidity.actual_coefficient_and_nonneighbor_deficit (G) (inner H) (D) U
    hUD hm.normalize.endpoint.atMostOne hm.endpoint.inner_edges x hx ha ℓ F
    (ClockedCompletedUpper.innerCoefficient_pos β) hκ
    (all_reduced_marked_le p β F hmacro hbound H hH)
  have hs := DecodedPatternOperations.union_score_normalize E p.scalar.rootBlock (outer H) (inner H) x hx.1
  rw [union_parts] at hs
  constructor
  · exact h.1.trans (div_le_div_of_nonneg_right (sub_le_sub_left hs F) (pow_nonneg ha.le 3))
  · exact h.2.trans (div_le_div_of_nonneg_right (sub_le_sub_left hs F)
      (mul_nonneg (mul_nonneg (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β).le) ha.le))

include hmacro hbound hH in
/-- The actual original score supplies positive inner mass automatically. -/
theorem rigidity_of_gain
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hgain : p.scalar.macroMaximum < H.edgePolynomial x) :
    0 < innerMass U x ∧
    ℓ - ClockedRawLaw.actualCoefficient p H x ≤ (F - H.edgePolynomial x) / (innerMass U x)^3 ∧
    weightedNonadjacency (G) (D) U x ≤ (F - H.edgePolynomial x) / (2 * ℓ * innerMass U x) := by
  have ha := ClockedRawPositiveInner.innerMass_pos_of_gain p β H hH x hx hgain
  exact ⟨ha, coefficient_and_nonneighbor_deficit p β F hmacro hbound H hH x hx ha⟩

end TuranUniversality.StructuralThree.ClockedActiveRigidity
