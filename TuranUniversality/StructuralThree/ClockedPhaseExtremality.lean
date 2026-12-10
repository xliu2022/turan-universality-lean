module

public import TuranUniversality.StructuralThree.ClockedPhaseEmbedding
public import TuranUniversality.StructuralThree.ClockedExactDensity

@[expose] public section

/-! # The full inner extremal space yields actual outer extremizers

The edge coordinate of the actual phase map is exactly six times the
completed score with the genuine inner edge coefficient.  At a completed
maximizer it equals the already proved ordinary density.  Thus the entire
inner extremal space, not a selected family of inner limits, is realized.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  ClockedCompletedUpper TuranUniversality.Computation Effective Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

theorem Parameters.readbackApproxProfile_edge (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (J : FiniteGraph 3) (hpos : 0 < J.1)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    p.readbackApproxProfile β A phase J.1 J.2 w (fun _ => (J.1 : ℝ)⁻¹) (SetFamily.edgeTest 3) =
      6 * (score (p.historyCore β A phase) payload (SetFamily.profile J (SetFamily.edgeTest 3)/6) w -
        FiniteReservoirModel.errorCoefficient p.scalar (root w) (reservoir w) / J.1) := by
  let a : Fin J.1 → ℝ := fun _ => (J.1 : ℝ)⁻¹
  have ha : ∑ i, a i = 1 := by simp [a,ne_of_gt hpos]
  have hj : J.2.edgePolynomial a = SetFamily.profile J (SetFamily.edgeTest 3)/6 := by
    have he : SetFamily.profile J (SetFamily.edgeTest 3) = 6 * J.2.edgePolynomial a := by
      rw [← SetFamily.weightedProfile_uniform J]
      change (RGraph.oneEdge 3).weightedHomDensity J.2 a = _
      rw [RGraph.weightedHomDensity_oneEdge]
      norm_num
    linarith
  change (RGraph.oneEdge 3).weightedHomDensity
    (PayloadSubstitution.graph (p.historyReservoir β A phase J.1).graph (.inl payload) J.2)
    (PayloadSubstitution.weights (.inl payload) (root w)
      (Sum.elim (core w) (FiniteReservoirModel.weights J.1 (reservoir w))) a) = _
  rw [RGraph.weightedHomDensity_oneEdge]
  change 6 * (PayloadSubstitution.graph (p.historyReservoir β A phase J.1).graph
    (.inl payload) J.2).edgePolynomial _ = _
  have ho : RootShadow.IsOuter (p.historyReservoir β A phase J.1).graph :=
    SaturatedReservoirExtension.isOuter (p.historyCore β A phase) Prod.fst
  rw [PayloadSubstitution.edgePolynomial _ _ _ ho _ _ _ ha]
  change 6 * ((FiniteCompletedScore.presentation (p.historyCore β A phase) J.1).graph.edgePolynomial
    (FiniteCompletedScore.weights J.1 w) + J.2.edgePolynomial a * (core w payload)^3) = _
  rw [FiniteCompletedScore.decorated_score (p.historyCore β A phase) payload
    (J.2.edgePolynomial a) J.1 hpos w,hj]

theorem Parameters.phaseMap_edge (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    p.phaseMap β A phase w W (SetFamily.edgeTest 3) =
      6 * score (p.historyCore β A phase) payload (W (SetFamily.edgeTest 3)/6) w := by
  obtain ⟨G,hpos,_,hsize,hlim,houter⟩ := p.phaseMap_has_approximants β A phase w hw W hW
  have hc : Continuous (fun κ : ℝ => score (p.historyCore β A phase) payload κ w) := by
    unfold score
    fun_prop
  have hk := ((tendsto_pi_nhds.mp hlim) (SetFamily.edgeTest 3)).div_const 6
  have hs := (hc.tendsto (W (SetFamily.edgeTest 3)/6)).comp hk
  have he := (tendsto_const_div_atTop_nhds_zero_nat
    (FiniteReservoirModel.errorCoefficient p.scalar (root w) (reservoir w))).comp hsize
  have ht := (hs.sub he).const_mul 6
  simp only [sub_zero] at ht
  have hf (n) := p.readbackApproxProfile_edge β A phase (G n) (hpos n) w
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp houter) (SetFamily.edgeTest 3))
    (ht.congr' (Eventually.of_forall (fun n => (hf n).symm)))

theorem Parameters.completed_maximizer_density (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w) :
    p.scalar.macroMaximum < completedScore p A phase w ∧
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) = 6 * completedScore p A phase w := by
  obtain ⟨v,F,hv,hgain,_,hd,_,_,_,_⟩ := ClockedExactDensity.exists_optimizers_exact_density.{0} p β A
  have he : completedScore p A phase w = F := by
    apply le_antisymm ((hv phase).2.2.1 w hw)
    rw [← (hv phase).2.1]
    exact hmax (v phase) (hv phase).1
  exact ⟨he ▸ hgain,he.symm ▸ hd⟩

/-- The full inner ordinary extremal space is mapped into the full outer
ordinary extremal space of the explicit primitive-recursive compiler. -/
theorem Parameters.phaseMap_extremal (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w)
    (W : SetFamily.Profile 3) (hW : W ∈ SetFamily.extremalProfiles (innerFamily β)) :
    p.phaseMap β A phase w W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) := by
  refine ⟨p.phaseMap_free β A phase w hw W hW.1,?_⟩
  have hk : W (SetFamily.edgeTest 3)/6 = ClockedCompletedUpper.innerCoefficient β := by
    change W (SetFamily.edgeTest 3)/6 = turanDensity (decodeGraph (forbiddenCompiler β))/6
    rw [hW.2]
    exact congrArg (fun x : ℝ => x/6) (GraphCodeSingleton.density_eq (forbiddenCompiler β))
  change p.phaseMap β A phase w W (SetFamily.edgeTest 3) =
    familyTuranDensity (ClockedOrdinaryCompiler.family p β)
  rw [p.phaseMap_edge β A phase w hw W hW.1,hk]
  exact (p.completed_maximizer_density β A phase w hw hmax).2.symm

theorem Parameters.phaseMap_extremal_image (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w) :
    p.phaseMap β A phase w '' SetFamily.extremalProfiles (innerFamily β) ⊆
      SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) := by
  rintro X ⟨W,hW,rfl⟩
  exact p.phaseMap_extremal β A phase w hw hmax W hW

/-- A completed maximizer gives an actual homeomorphic copy of the entire
inner extremal space.  Positivity is derived from maximality and the proved
halting-core gain, rather than imposed as a separate profile assumption. -/
noncomputable def Parameters.maximizerPhaseHomeomorph (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w) :
    SetFamily.extremalProfiles (innerFamily β) ≃ₜ
      (p.phaseMap β A phase w '' SetFamily.extremalProfiles (innerFamily β)) :=
  p.innerExtremalPhaseHomeomorph β A phase (ClockedCompletedUpper.innerCoefficient β)
    (ClockedCompletedUpper.innerCoefficient_le β) w hw
    (p.completed_maximizer_density β A phase w hw hmax).1

end TuranUniversality.StructuralThree.ClockedFixedParameters
