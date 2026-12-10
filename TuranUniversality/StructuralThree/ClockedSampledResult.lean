module

public import TuranUniversality.StructuralThree.ClockedRawLaw

/-!
# Covered representative samples are actual decorated reduction results

The sampled weights need not arise by selecting a leaf of a reduction
law.  Coverage of their actual positive support proves reducedness.
The whole original inner graph and its original normalized weights are
retained, so the resulting coefficient and score are literal ones.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedSampledResult

open TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction
  ProtectedReducedBridge

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (β : BinaryWord) (H : RGraph (p.Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x y : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
  (hy : ProbabilityWeights y) (hroots : ∀ r, y (.inl r) = x (.inl r))
  (a : Data) (ha : a ∈ endpointData H)
  (hsingle : ∀ b ∈ endpointData H, b ≠ a → y (.inr b) = 0)
  (hcover : DecodedMatchingExtraction.Covered (ClockedRawLaw.outerGraph p H)
    (dataSupport y))

/-- A genuine terminal result on the unchanged original carrier. -/
noncomputable def resultOfSample :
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
    active := some a
    probability := hy
    reduced := (RootedRandomReduction.reduced_iff_shadow _
      (DecodedPatternOperations.isOuter_normalize _ _ _ (outer_isOuter H)) y).mpr
      (fun b c hb hc hbc => hcover b ((mem_dataSupport y b).mpr hb)
        c ((mem_dataSupport y c).mpr hc) hbc)
    roots_fixed := hroots
    active_mem := by
      intro b hb
      exact Option.some.inj hb ▸ ha
    single_endpoint := by
      intro b hb hne
      exact hsingle b hb (fun hba => hne (congrArg some hba.symm)) }

@[simp] theorem terminal_weights :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).terminal.weights = y := rfl

@[simp] theorem terminal_active :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).terminal.active = some a := rfl

@[simp] theorem outerGraph_eq :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).outerGraph =
      ClockedRawLaw.outerGraph p H := rfl

@[simp] theorem innerGraph_eq :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).innerGraph = inner H := rfl

@[simp] theorem coefficient_eq :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).coefficient =
      ClockedRawLaw.actualCoefficient p H x := rfl

@[simp] theorem score_eq :
    (resultOfSample p β H hH x y hx hy hroots a ha hsingle hcover).score =
      (ClockedRawLaw.outerGraph p H).edgePolynomial y +
        ClockedRawLaw.actualCoefficient p H x * (y (.inr a))^3 := rfl

end TuranUniversality.StructuralThree.ClockedSampledResult
