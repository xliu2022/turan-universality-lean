module

public import TuranUniversality.StructuralThree.PayloadReadbackDensity
public import TuranUniversality.StructuralThree.ClockedSubstitutionTests

@[expose] public section

/-! # Ordinary readback tests for the actual clocked phase construction

The augmented finite test is independent of the input.  Its literal
ordinary homomorphism density recovers every inner test, including tests
with isolated vertices.  All root, code, phase and legality hypotheses of
the counting lemma are discharged by the actual accepting-history model.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  CylinderReservoirLegality TuranUniversality.Computation Effective ThreeSlotDensity
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u v
variable {U : Type u} [Fintype U] [DecidableEq U]
  {Inner : Type v} [Fintype Inner] [DecidableEq Inner]

noncomputable def Parameters.readbackTest (p : Parameters) (phase : Bool) (K : RGraph U 3) :
    RGraph (SharedPayloadTest.Vertex p.Roots U) 3 :=
  SharedPayloadTest.graph (p.test phase) K

noncomputable def Parameters.finiteReadback (p : Parameters) (phase : Bool)
    (K : FiniteGraph 3) : FiniteGraph 3 :=
  FiniteGraph.ofRGraph (p.readbackTest phase K.2)

noncomputable def Parameters.readbackFactor (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) (k : ℕ) : ℝ :=
  (p.historyLabeling β A).phaseAmplitude phase w * (core w payload)^k

theorem Parameters.readbackFactor_pos (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) (k : ℕ)
    (ha : 0 < (p.historyLabeling β A).phaseAmplitude phase w) (hp : 0 < core w payload) :
    0 < p.readbackFactor β A phase w k := mul_pos ha (pow_pos hp k)

/-- Every actual completed probability profile above the fixed baseline
has strictly positive readback factors, at every finite test order. -/
theorem Parameters.readbackFactor_pos_of_gain (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (κ : ℝ) (hκ : κ ≤ ConcreteInnerGap.uniformUpper)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hgain : p.scalar.macroMaximum < score (p.historyCore β A phase) payload κ w) (k : ℕ) :
    0 < p.readbackFactor β A phase w k := by
  have ha := (p.historyLabeling β A).phaseAmplitude_pos_of_gain p.scalar p.modules
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
    (2*p.moduleHalf) p.admissible ConcreteInnerGap.uniformUpper_bounds.1
    OrdinaryConcreteDeclaredReduction.uniformUpper_le A.width_le_height phase
    ⟨∅,by simp⟩ κ hκ w hw hgain
  have hn : 0 ≤ core w payload := hw.1 _
  have hp : core w payload ≠ 0 := by
    intro he
    simp [Labeling.phaseAmplitude,he] at ha
  exact p.readbackFactor_pos β A phase w k ha (lt_of_le_of_ne hn (Ne.symm hp))

theorem Parameters.historySubstitution_readback_density (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (hn : 0 < n)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (a : Inner → ℝ) (ha : ∑ i, a i = 1) (K : RGraph U 3) :
    (p.readbackTest phase K).weightedHomDensity
      (PayloadSubstitution.graph (p.historyReservoir β A phase n).graph (.inl payload) J)
      (PayloadSubstitution.weights (.inl payload) (root w)
        (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a) =
      p.readbackFactor β A phase w (Fintype.card U) * K.weightedHomDensity J a := by
  let L := p.historyLabeling β A
  let P := p.historyReservoir β A phase n
  let G := P.graph
  let o : Vertex A.height (A.interior+2) ⊕ FiniteCompletedScore.Reservoir p.PhysicalKinds n :=
    .inl payload
  let b : Vertex A.height (A.interior+2) ⊕ FiniteCompletedScore.Reservoir p.PhysicalKinds n :=
    corePhasePort (if phase then 1 else 0)
  let neutral := StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)
  have hG : RootShadow.IsOuter G :=
    SaturatedReservoirExtension.isOuter (p.historyCore β A phase) Prod.fst
  have hbase := p.historyReservoir_free β A phase n
  have hsub := p.historySubstitution_free β A phase n J i hJ
  have hT (f) : (p.test phase).IsHom (PayloadSubstitution.graph G o J) f ↔
      ∀ j, Slot o b P.kind neutral j (PayloadReadback.projection o (f j)) := by
    rw [p.test_hom_iff_outer β phase _ hsub,PayloadSubstitution.outer_part G o J hG]
    change (p.test phase).IsHom (G.inverseImage (PayloadReadback.projection o)) f ↔ _
    rw [RGraph.isHom_inverseImage_iff]
    exact p.test_hom_iff_slots L phase ⟨∅,by simp⟩ Prod.fst β hbase _
  have hb : b ≠ o := by
    simp [b,o,corePhasePort,phasePort,payload]
  have ho : P.kind o ≠ neutral := by
    change StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding) ≠
      StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)
    simp [StructuralPhysicalTypes.payload,StructuralPhysicalTypes.neutral]
  have hd := PayloadReadback.weighted_density (p.test phase) K G o b P.kind neutral hb ho J
    hG hT (root w) (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a ha
  change (p.readbackTest phase K).weightedHomDensity _ _ = _ at hd
  rw [hd]
  change ((∏ r, root w r) * core w payload * core w (phasePort (if phase then 1 else 0)) *
    (typePartition (Sum.elim L.kind Prod.fst)).mass
      (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) neutral) *
        (core w payload)^Fintype.card U * K.weightedHomDensity J a = _
  rw [SaturatedReservoirExtension.mass_sum,FiniteReservoirModel.mass n hn]
  rfl

/-- The opposite phase admits no homomorphism of the augmented test, even
when its inner graph is empty or consists entirely of isolated vertices. -/
theorem Parameters.historySubstitution_readback_opposite (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (x : p.Roots ⊕ ((Vertex A.height (A.interior+2) ⊕
      FiniteCompletedScore.Reservoir p.PhysicalKinds n) ⊕ Inner) → ℝ) (K : RGraph U 3) :
    (p.readbackTest (!phase) K).weightedHomDensity
      (PayloadSubstitution.graph (p.historyReservoir β A phase n).graph (.inl payload) J) x = 0 := by
  apply RGraph.weightedHomDensity_eq_zero_of_homFree
  rintro ⟨f,hf⟩
  have ht := hf.comp (SharedPayloadTest.base_hom (p.test (!phase)) K)
  have ho := (p.test_hom_iff_outer β (!phase) _
    (p.historySubstitution_free β A phase n J i hJ) _).mp ht
  have houter : RootShadow.IsOuter (p.historyReservoir β A phase n).graph :=
    SaturatedReservoirExtension.isOuter (p.historyCore β A phase) Prod.fst
  rw [PayloadSubstitution.outer_part _ _ _ houter] at ho
  have hp := (p.test (!phase)).isHom_inverseImage_iff (p.historyReservoir β A phase n).graph
    (Sum.map id (PayloadSubstitution.collapse (.inl payload))) _ |>.mp ho
  exact p.wrong_test_homFree (p.historyLabeling β A) phase ⟨∅,by simp⟩ Prod.fst β
    (p.historyReservoir_free β A phase n) ⟨_,hp⟩

end TuranUniversality.StructuralThree.ClockedFixedParameters
