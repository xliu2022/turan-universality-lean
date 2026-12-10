module

public import TuranUniversality.StructuralThree.ClockedActiveRigidity

@[expose] public section

/-! # Original endpoint mass and inner-coefficient rigidity

Code normalization preserves the actual shadow, so the active-first
nonneighbor estimate is exactly an estimate on the original graph.  A
positive strip above the macro maximum also gives a fixed positive lower
bound on the original endpoint mass.  Both denominators in active-first
rigidity can therefore be bounded independently of the original host.
-/

namespace TuranUniversality.StructuralThree.RootedGraphSplit

variable {Roots Data : Type*} [DecidableEq Roots] [DecidableEq Data]

theorem endpointData_eq_empty_of_isOuter (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootShadow.IsOuter H) : endpointData H = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨e, he, _⟩ := (mem_endpointData H a).mp ha
  obtain ⟨he, hempty⟩ := (GuardedEndpointModel.mem_innerPart H e).mp he
  obtain ⟨r, hr⟩ := hH e he
  have hrl : r ∈ e.toLeft := Finset.mem_toLeft.mpr hr
  simp [hempty] at hrl

theorem pairUncovered_iff_not_shadow (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootShadow.IsOuter H) (a b : Data) (hab : a ≠ b) :
    RandomMerge.PairUncovered H (.inr a) (.inr b) ↔ ¬ RootShadow.Adjacent H a b := by
  rw [RootShadow.adjacent_iff_pair_covered H hH hab]
  simp only [RandomMerge.PairUncovered, not_exists, not_and]

end TuranUniversality.StructuralThree.RootedGraphSplit

namespace TuranUniversality.StructuralThree.ClockedInnerRigidity

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction ProtectedReducedBridge
  ProtectedActiveNonneighbors

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3)

local notation "G" => ClockedRawLaw.outerGraph p H
local notation "U" => Finset.image Sum.inr (endpointData H)
local notation "D" => (RootedRandomReduction.dataVertices : Finset (p.Roots ⊕ Data))
local notation "ℓ" => ClockedCompletedUpper.innerCoefficient β

theorem nonneighbor_eq_original (x : p.Roots ⊕ Data → ℝ) :
    weightedNonadjacency (G) (D) U x = weightedNonadjacency (outer H) (D) U x := by
  classical
  unfold weightedNonadjacency
  apply Finset.sum_congr rfl
  intro a ha
  apply congrArg (fun z => x a * z)
  unfold exteriorMass
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨hbd, hbU⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b₀, _, rfl⟩ := Finset.mem_image.mp hbd
  have hab : a₀ ≠ b₀ := by
    intro heq
    exact hbU (Finset.mem_image.mpr ⟨a₀, ha₀, congrArg Sum.inr heq⟩)
  have hnorm := DecodedPatternOperations.isOuter_normalize (codePairs p.scalar.codes)
    p.scalar.rootBlock (outer H) (outer_isOuter H)
  have heq : RandomMerge.PairUncovered (G) (.inr a₀) (.inr b₀) ↔
      RandomMerge.PairUncovered (outer H) (.inr a₀) (.inr b₀) := by
    rw [pairUncovered_iff_not_shadow (G) hnorm a₀ b₀ hab,
      pairUncovered_iff_not_shadow (outer H) (outer_isOuter H) a₀ b₀ hab]
    exact not_congr (DecodedPatternOperations.shadow_normalize (codePairs p.scalar.codes)
      p.scalar.rootBlock (outer H) a₀ b₀)
  rw [propext heq]

variable (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

include hH in
/-- Every genuine outer graph has score at most the macro value, for
every input, whether or not its machine halts. -/
theorem outer_graph_score_le_macro (houter : RootShadow.IsOuter H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) : H.edgePolynomial x ≤ p.scalar.macroMaximum := by
  apply le_of_not_gt
  intro hgain
  have ha := ClockedRawPositiveInner.innerMass_pos_of_gain p β H hH x hx hgain
  have hU := endpointData_eq_empty_of_isOuter H houter
  simp only [hU, Finset.image_empty, innerMass, Finset.sum_empty, lt_self_iff_false] at ha

include hH in
theorem outer_score_le_macro (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    (outer H).edgePolynomial x ≤ p.scalar.macroMaximum :=
  outer_graph_score_le_macro p β (outer H)
    (RootedGraphPatterns.free_of_subgraph _ (outer H) H (outer_edges_subset H) hH)
    (outer_isOuter H) x hx

include hH in
/-- The original score gain is paid for by the original inner mass. -/
theorem score_le_macro_add_mass (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    H.edgePolynomial x ≤ p.scalar.macroMaximum + ℓ * innerMass U x := by
  have hm := ClockedActiveRigidity.model p β H hH
  have hκ : ClockedRawLaw.actualCoefficient p H x ≤ ℓ :=
    ProtectedReducedBridge.innerCoefficient_le_density (decodeGraph (forbiddenCompiler β))
      (inner H) (endpointData H) hm.endpoint.inner_edges hm.endpoint.inner_free x hx.1
  have ha : 0 ≤ innerMass U x := innerMass_nonneg U x (fun a _ => hx.1 a)
  have ha1 : innerMass U x ≤ 1 := by
    unfold innerMass
    calc
      _ ≤ ∑ a, x a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => hx.1 a)
      _ = 1 := hx.2
  have hcube : (innerMass U x)^3 ≤ innerMass U x := by
    nlinarith [mul_le_mul_of_nonneg_left ha1 ha,
      mul_le_mul_of_nonneg_left ha1 (sq_nonneg (innerMass U x))]
  have hs := ProtectedPayloadGraph.actual_score_factorization (outer H) (inner H) U
    hm.endpoint.atMostOne hm.endpoint.inner_edges x (fun a _ => hx.1 a)
  rw [union_parts] at hs
  have hk := mul_le_mul_of_nonneg_right hκ (pow_nonneg ha 3)
  have hc := mul_le_mul_of_nonneg_left hcube (ClockedCompletedUpper.innerCoefficient_pos β).le
  have hb := outer_score_le_macro p β H hH x hx
  change H.edgePolynomial x = (outer H).edgePolynomial x +
    ClockedRawLaw.actualCoefficient p H x * (innerMass U x)^3 at hs
  linarith

include hH in
theorem mass_lower_of_near (F : ℝ)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F - (F-p.scalar.macroMaximum)/2 ≤ H.edgePolynomial x) :
    (F-p.scalar.macroMaximum)/(2*ℓ) ≤ innerMass U x := by
  have hs := score_le_macro_add_mass p β H hH x hx
  apply (div_le_iff₀ (mul_pos (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β))).mpr
  linarith

variable (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{u} p β F)

include hH hmacro hbound in
theorem original_deficit (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass U x) :
    ℓ - ClockedRawLaw.actualCoefficient p H x ≤ (F-H.edgePolynomial x)/(innerMass U x)^3 ∧
    weightedNonadjacency (outer H) (D) U x ≤ (F-H.edgePolynomial x)/(2*ℓ*innerMass U x) := by
  have h := ClockedActiveRigidity.coefficient_and_nonneighbor_deficit p β F hmacro hbound H hH x hx ha
  rwa [nonneighbor_eq_original p H x] at h

end TuranUniversality.StructuralThree.ClockedInnerRigidity
