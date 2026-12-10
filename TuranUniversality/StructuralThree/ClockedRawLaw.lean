module

public import TuranUniversality.StructuralThree.ClockedGlobalUpper

/-!
# Actual terminal laws retain the original coordinates and candidate classes

The finite law acts on the fixed normalized outer graph.  Every leaf is
an actual reduced decorated result with the original inner graph and its
original normalized coefficient.  No leaf changes the candidate class
assigned to an original vertex, so coordinate and category expectations
can be used before selecting any score-increasing terminal outcome.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedRawLaw

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]

noncomputable def outerGraph (H : RGraph (p.Roots ⊕ Data) 3) : RGraph (p.Roots ⊕ Data) 3 :=
  DecodedPatternOperations.normalize (codePairs p.scalar.codes) p.scalar.rootBlock (outer H)

noncomputable def actualCoefficient (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) : ℝ :=
  StructuralThree.innerCoefficient (inner H) ((endpointData H).image Sum.inr) x

abbrev Law (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) :=
  ProtectedRandomReduction.Certificate (outerGraph p H) RootedRandomReduction.dataVertices
    ((endpointData H).image Sum.inr) (actualCoefficient p H x) x

variable (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ) (C : Law p H x)

noncomputable def selectedData (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) : Data :=
  Classical.choose (Finset.mem_image.mp (C.origin.of_leaf hs).1)

theorem selectedData_mem (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) :
    selectedData p H x C s hs ∈ endpointData H :=
  (Classical.choose_spec (Finset.mem_image.mp (C.origin.of_leaf hs).1)).1

theorem selectedData_eq (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) :
    Sum.inr (selectedData p H x C s hs) = s.1 :=
  (Classical.choose_spec (Finset.mem_image.mp (C.origin.of_leaf hs).1)).2

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (hx : ProbabilityWeights x)

noncomputable def resultOfLeaf (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) :
    Result (Data := Data) (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
      (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
      (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
        (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
        (StructuralClockedMachine.rules p.padding β)) where
  outerGraph := outerGraph p H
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
    weights := s.2
    active := some (selectedData p H x C s hs)
    probability := C.probability.of_leaf hs
    reduced := C.reduced.of_leaf hs
    roots_fixed := fun i => (C.outside.of_leaf hs) (Sum.inl i)
      (RootedRandomReduction.inl_not_mem_dataVertices i)
    active_mem := by
      intro a ha
      have heq := Option.some.inj ha
      exact heq ▸ selectedData_mem p H x C s hs
    single_endpoint := by
      intro a ha hne
      apply (C.single_endpoint.of_leaf hs) (Sum.inr a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
      intro heq
      have hsame : selectedData p H x C s hs = a :=
        Sum.inr.inj ((selectedData_eq p H x C s hs).trans heq.symm)
      exact hne (congrArg some hsame) }

theorem result_weights (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) :
    (resultOfLeaf p H x C β hH hx s hs).terminal.weights = s.2 := rfl

theorem result_score (s : (p.Roots ⊕ Data) × (p.Roots ⊕ Data → ℝ)) (hs : C.law.Leaf s) :
    (resultOfLeaf p H x C β hH hx s hs).score =
      ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x) s := by
  change (outerGraph p H).edgePolynomial s.2 + actualCoefficient p H x *
      (s.2 (Sum.inr (selectedData p H x C s hs)))^3 =
    (outerGraph p H).edgePolynomial s.2 + actualCoefficient p H x * (s.2 s.1)^3
  rw [selectedData_eq]

include hH hx in
theorem all_score_le (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F) :
    C.law.All (fun s =>
      ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x) s ≤ F) := by
  apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
  intro s hs
  have h := ClockedGlobalUpper.result_score_le p β F hmacro hbound
    (resultOfLeaf p H x C β hH hx s hs)
  rwa [result_score] at h

include hH hx in
/-- The law and every coordinate expectation are conclusions of the
original legal graph and weights; positive inner mass supplies its endpoint. -/
theorem exists_law (ha : 0 < innerMass ((endpointData H).image Sum.inr) x) :
    ∃ C : Law p H x, H.edgePolynomial x ≤
      C.law.expect (ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x)) := by
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  obtain ⟨C, hC⟩ := ProtectedReducedBridge.exists_normalized_law
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
    (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock _
    (outer H) (inner H) (endpointData H) hm x hx ha
  exact ⟨C, by simpa only [union_parts, outerGraph, actualCoefficient] using hC⟩

end TuranUniversality.StructuralThree.ClockedRawLaw
