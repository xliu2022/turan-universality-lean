module

public import TuranUniversality.StructuralThree.ClockedHaltingLosses

/-!
# Arbitrary single-endpoint samples obey the true density bound

The sample need not have covered support.  It is expanded using the whole
original inner graph and its original normalized weights.  Actual cloning
preserves the compiled grammar, so the ordinary global bound applies.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedSampledScore

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "L" => StructuralWindowCompiler.family term init seed (StructuralClockedMachine.rules p.padding β)

theorem exists_expansion (G J : RGraph (p.Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E (payload term) p.scalar.rootBlock L G J U)
    (x y : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (hy : ProbabilityWeights y)
    (ha : innerMass (U.image Sum.inr) x ≠ 0) (a : Data) (haU : a ∈ U)
    (hsingle : ∀ b ∈ U, b ≠ a → y (.inr b) = 0) :
    ∃ (K : RGraph (p.Roots ⊕ Data) 3) (w : p.Roots ⊕ Data → ℝ),
      RootedGraphPatterns.Free (p.rootedFamily β) K ∧ ProbabilityWeights w ∧
        K.edgePolynomial w = G.edgePolynomial y +
          StructuralThree.innerCoefficient J (U.image Sum.inr) x * (y (.inr a))^3 := by
  have hs : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr a → y v = 0 := by
    intro v hv hne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact hsingle b hb (fun hba => hne (congrArg Sum.inr hba))
  let w := ProtectedWeightExpansion.weights x (U.image Sum.inr) (Sum.inr a) y
  have hw : ProbabilityWeights w := ProtectedWeightExpansion.probability x
    (U.image Sum.inr) (Sum.inr a) y (Finset.mem_image.mpr ⟨a,haU,rfl⟩) ha
    (fun v _ => hx.1 v) hy hs
  have hm := h.clone a haU
  have hsem := (RootedStrictComplete.semantic_iff P E (payload term) p.scalar.rootBlock L
    _ J U).mpr hm
  have hfree := (RootedCompleteCompiler.model_iff_union P E (payload term) p.scalar.rootBlock
    (RootedStrictComplete.separated L) _ J U hm.endpoint.endpoint_eq hm.endpoint.outer
    (RootedStrictComplete.positive_separated L (StructuralWindowCompiler.positive term init seed
      (StructuralClockedMachine.rules p.padding β)))).mpr hsem
  refine ⟨ProtectedPayloadGraph.union (GuardedRootClone.graph G U a) J, w, hfree, hw, ?_⟩
  exact ProtectedTerminalExpansion.actual_score G J x y U a haU ha h.endpoint.inner_edges hs

theorem score_le_bound (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
    (hbound : DecoratedUpperBound.{u} p β F)
    (G J : RGraph (p.Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E (payload term) p.scalar.rootBlock L G J U)
    (x y : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (hy : ProbabilityWeights y)
    (ha : innerMass (U.image Sum.inr) x ≠ 0) (a : Data) (haU : a ∈ U)
    (hsingle : ∀ b ∈ U, b ≠ a → y (.inr b) = 0) :
    G.edgePolynomial y + StructuralThree.innerCoefficient J (U.image Sum.inr) x * (y (.inr a))^3 ≤ F := by
  obtain ⟨K,w,hK,hw,he⟩ := exists_expansion p β G J U h x y hx hy ha a haU hsingle
  rw [← he]
  exact ClockedGlobalUpper.rooted_score_le p β F hmacro hbound K hK w hw

theorem score_le_density (A : History p β)
    (G J : RGraph (p.Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E (payload term) p.scalar.rootBlock L G J U)
    (x y : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (hy : ProbabilityWeights y)
    (ha : innerMass (U.image Sum.inr) x ≠ 0) (a : Data) (haU : a ∈ U)
    (hsingle : ∀ b ∈ U, b ≠ a → y (.inr b) = 0) :
    G.edgePolynomial y + StructuralThree.innerCoefficient J (U.image Sum.inr) x * (y (.inr a))^3 ≤
      densityScore p β :=
  score_le_bound p β (densityScore p β) (macro_lt_densityScore p β A).le
    (ClockedHaltingLosses.decorated_bound p β A) G J U h x y hx hy ha a haU hsingle

theorem original_sample_le_density (A : History p β)
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x y : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) (hy : ProbabilityWeights y)
    (ha : innerMass ((endpointData H).image Sum.inr) x ≠ 0)
    (a : Data) (haU : a ∈ endpointData H)
    (hsingle : ∀ b ∈ endpointData H, b ≠ a → y (.inr b) = 0) :
    (outer H).edgePolynomial y +
      StructuralThree.innerCoefficient (inner H) ((endpointData H).image Sum.inr) x * (y (.inr a))^3 ≤
        densityScore p β :=
  score_le_density p β A (outer H) (inner H) (endpointData H)
    ((StructuralWindowCompiler.model_iff term init seed P E p.scalar.rootBlock
      (StructuralClockedMachine.rules p.padding β) H).mp hH) x y hx hy ha a haU hsingle

end TuranUniversality.StructuralThree.ClockedSampledScore
