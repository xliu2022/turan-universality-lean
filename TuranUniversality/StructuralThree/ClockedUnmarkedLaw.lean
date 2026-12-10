module

public import TuranUniversality.StructuralThree.ClockedRawLaw
public import TuranUniversality.StructuralThree.ActualCandidateMass

/-!
# The original-coordinate finite law when the inner mass is zero

The full original inner graph stays in the semantic model.  Its endpoint
coordinates are zero at every leaf of the actual unmarked reduction.
Every leaf is therefore a genuine decorated result with active position
`none`, while all original coordinate and candidate-class expectations
are preserved.  No positive-gain or positive-inner-mass premise is used.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedUnmarkedLaw

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

abbrev Law (c : p.Roots ⊕ Data) :=
  FiniteDecoratedReduction.Certificate (ClockedRawLaw.outerGraph p H)
    RootedRandomReduction.dataVertices c 0 x

variable (c : p.Roots ⊕ Data) (C : Law p H x c)
  (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (hx : ProbabilityWeights x) (hzero : innerMass ((endpointData H).image Sum.inr) x = 0)

include hx hzero in
theorem zero_endpoints : C.law.All (fun y => ∀ a ∈ endpointData H, y (.inr a) = 0) := by
  have h := EndpointUnmarkedReduction.certificate_zero_endpoints
    (ClockedRawLaw.outerGraph p H) RootedRandomReduction.dataVertices
    ((endpointData H).image Sum.inr) c x (fun v _ => hx.1 v) hzero C
  exact h.imp fun _ hy a ha => hy (.inr a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

noncomputable def resultOfLeaf (y : p.Roots ⊕ Data → ℝ) (hy : C.law.Leaf y) :
    Result (Data := Data) (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
      (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
      (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
        (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
        (StructuralClockedMachine.rules p.padding β)) where
  outerGraph := ClockedRawLaw.outerGraph p H
  innerGraph := inner H
  endpoints := endpointData H
  decorationWeights := x
  decoration_probability := hx
  model := ((StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH).normalize
  code_fixed := DecodedPatternOperations.normalize_code_fixed _ _ _
  block_fixed := DecodedPatternOperations.normalize_block_fixed _ _ _
  terminal := {
    weights := y
    active := none
    probability := C.probability.of_leaf hy
    reduced := C.reduced.of_leaf hy
    roots_fixed := fun i => (C.outside.of_leaf hy) (.inl i)
      (RootedRandomReduction.inl_not_mem_dataVertices i)
    active_mem := by intro a ha; cases ha
    single_endpoint := fun a ha _ => (zero_endpoints p H x c C hx hzero).of_leaf hy a ha }

theorem result_weights (y : p.Roots ⊕ Data → ℝ) (hy : C.law.Leaf y) :
    (resultOfLeaf p H x c C β hH hx hzero y hy).terminal.weights = y := rfl

theorem result_score (y : p.Roots ⊕ Data → ℝ) (hy : C.law.Leaf y) :
    (resultOfLeaf p H x c C β hH hx hzero y hy).score =
      (ClockedRawLaw.outerGraph p H).edgePolynomial y := by
  exact add_zero _

theorem mean_candidate_mass (Q : Finset p.PhysicalKinds → Prop) [DecidablePred Q] :
    C.law.expect (fun y => ActualCandidateMass.mass (codePairs p.scalar.codes) H Q
      (fun a => y (.inr a))) =
      ActualCandidateMass.mass (codePairs p.scalar.codes) H Q (fun a => x (.inr a)) := by
  have h := C.mean_category (ActualCandidateMass.vertexClass (codePairs p.scalar.codes) H Q)
  simpa only [ActualCandidateMass.vertex_sum] using h

include hH hx hzero in
theorem all_score_le (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F) :
    C.law.All (fun y => (ClockedRawLaw.outerGraph p H).edgePolynomial y ≤ F) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro y hy
  have h := ClockedGlobalUpper.result_score_le p β F hmacro hbound
    (resultOfLeaf p H x c C β hH hx hzero y hy)
  rwa [result_score] at h

include hH hx hzero in
/-- An actual original legal weighting always has this full finite law
in the zero-inner-mass branch.  Its expected outer score dominates the
original graph's score, and every original coordinate has the same mean. -/
theorem exists_law :
    ∃ c : p.Roots ⊕ Data, ∃ C : Law p H x c,
      H.edgePolynomial x ≤ C.law.expect (ClockedRawLaw.outerGraph p H).edgePolynomial := by
  classical
  have hpos : ∃ c : p.Roots ⊕ Data, 0 < x c := by
    by_contra hn
    push Not at hn
    have hs : (∑ v, x v) ≤ 0 := Finset.sum_nonpos fun v _ => hn v
    rw [hx.2] at hs
    norm_num at hs
  obtain ⟨c, _⟩ := hpos
  obtain ⟨C⟩ := FiniteDecoratedReduction.exists_certificate
    (ClockedRawLaw.outerGraph p H) RootedRandomReduction.dataVertices c
    (by norm_num : (0 : ℝ) ≤ 0) x hx
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  have hJ := EndpointUnmarkedReduction.inner_score_zero (inner H)
    ((endpointData H).image Sum.inr) hm.normalize.endpoint.inner_edges x
    (EndpointUnmarkedReduction.zero_on_of_mass_zero x _ (fun v _ => hx.1 v) hzero)
  refine ⟨c, C, ?_⟩
  rw [C.mean_outer]
  have hn := DecodedPatternOperations.union_score_normalize (codePairs p.scalar.codes)
    p.scalar.rootBlock (outer H) (inner H) x hx.1
  rw [union_parts, ProtectedPayloadGraph.actual_edgePolynomial _ _ _
    hm.normalize.endpoint.atMostOne hm.normalize.endpoint.inner_edges x, hJ, add_zero] at hn
  exact hn

end TuranUniversality.StructuralThree.ClockedUnmarkedLaw
