module

public import TuranUniversality.StructuralThree.ClockedPhaseExtremality

@[expose] public section

/-! # The two fixed ordinary observables on the actual phase images

The finite test identities pass to the actual role substitution limit.
The coordinate swap makes their positive values identical in the two
phases.  Both complete inner extremal spaces are thereby realized as
disjoint compact outer extremal subspaces.  Exhaustion of all outer
extremizers is deliberately a separate assertion.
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

universe u
variable {Inner : Type u} [Fintype Inner] [DecidableEq Inner]

theorem Parameters.readbackApproxProfile_test_coordinates (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (n : ℕ) (hn : 0 < n)
    (J : RGraph Inner 3) (i : Inner) (hJ : (decodeGraph (forbiddenCompiler β)).HomFree J)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (a : Inner → ℝ) (ha : ProbabilityWeights a) :
    p.readbackApproxProfile β A phase n J w a (p.finiteTest phase) =
      (p.historyLabeling β A).phaseAmplitude phase w ∧
    p.readbackApproxProfile β A phase n J w a (p.finiteTest (!phase)) = 0 := by
  have hp := PayloadSubstitution.probability (.inl payload) (root w)
    (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w))) a
    (FiniteCompletedScore.probability n hn w hw) ha
  unfold Parameters.readbackApproxProfile Parameters.finiteTest SetFamily.weightedProfile
  rw [RGraph.weightedHomDensity_source_ofRGraph _ _ _ hp.2,
    RGraph.weightedHomDensity_source_ofRGraph _ _ _ hp.2]
  exact p.historySubstitution_test_densities β A phase n hn J i hJ w a ha.2

theorem Parameters.phaseMap_test_coordinates (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    p.phaseMap β A phase w W (p.finiteTest phase) =
      (p.historyLabeling β A).phaseAmplitude phase w ∧
    p.phaseMap β A phase w W (p.finiteTest (!phase)) = 0 := by
  obtain ⟨G,hpos,hfree,_,_,houter⟩ := p.phaseMap_has_approximants β A phase w hw W hW
  let a : (n : ℕ) → Fin (G n).1 → ℝ := fun n _ => ((G n).1 : ℝ)⁻¹
  have ha (n : ℕ) : ProbabilityWeights (a n) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
    simp [a,ne_of_gt (hpos n)]
  have he (n) := p.readbackApproxProfile_test_coordinates β A phase (G n).1 (hpos n)
    (G n).2 ⟨0,hpos n⟩ (hfree n) w hw (a n) (ha n)
  constructor
  · exact tendsto_nhds_unique ((tendsto_pi_nhds.mp houter) (p.finiteTest phase))
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (he n).1.symm)))
  · exact tendsto_nhds_unique ((tendsto_pi_nhds.mp houter) (p.finiteTest (!phase)))
      (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (he n).2.symm)))

theorem Parameters.phaseMap_fixed_coordinates (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    (p.phaseMap β A phase w W (p.finiteTest false),
      p.phaseMap β A phase w W (p.finiteTest true)) =
    if phase then (0,(p.historyLabeling β A).phaseAmplitude phase w)
    else ((p.historyLabeling β A).phaseAmplitude phase w,0) := by
  have ht := p.phaseMap_test_coordinates β A phase w hw W hW
  cases phase <;> simp only [Bool.not_false, Bool.not_true] at ht
  · exact Prod.ext ht.1 ht.2
  · exact Prod.ext ht.2 ht.1

theorem Parameters.phaseAmplitude_pos_of_maximizer (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w) :
    0 < (p.historyLabeling β A).phaseAmplitude phase w := by
  simpa only [Parameters.readbackFactor,pow_zero,mul_one] using
    p.readbackFactor_pos_of_gain β A phase (ClockedCompletedUpper.innerCoefficient β)
      (ClockedCompletedUpper.innerCoefficient_le β) w hw
      (p.completed_maximizer_density β A phase w hw hmax).1 0

theorem Parameters.phaseAmplitude_common (p : Parameters) (β : BinaryWord) (A : p.History β)
    (w : Bool → Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hswap : w true = w false ∘ Labeling.coordinateSwap) (phase : Bool) :
    (p.historyLabeling β A).phaseAmplitude phase (w phase) =
      (p.historyLabeling β A).phaseAmplitude false (w false) := by
  cases phase
  · rfl
  · rw [hswap]
    exact (p.historyLabeling β A).phaseAmplitude_swap false (w false)

private theorem singleton_extremal_nonempty (P : GraphCode)
    (hP : (decodeGraph P).edges.Nonempty) :
    (SetFamily.extremalProfiles (GraphCodeSingleton.family P)).Nonempty := by
  apply SetFamily.extremalProfiles_nonempty _ (by decide)
  intro B hB
  have h : B = decodeGraphCode P := Finset.mem_singleton.mp hB
  subst B
  exact hP

theorem inner_extremal_nonempty (β : BinaryWord) :
    (SetFamily.extremalProfiles (innerFamily β)).Nonempty :=
  singleton_extremal_nonempty (forbiddenCompiler β) (forbiddenCompiler_has_edges β)

noncomputable def Parameters.phaseImage (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    Set (SetFamily.Profile 3) :=
  p.phaseMap β A phase w '' SetFamily.extremalProfiles (innerFamily β)

theorem Parameters.phaseImage_compact (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    IsCompact (p.phaseImage β A phase w) :=
  (SetFamily.isCompact_extremalProfiles (innerFamily β)).image
    (p.continuous_phaseMap β A phase w)

theorem Parameters.phaseImage_nonempty (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    (p.phaseImage β A phase w).Nonempty :=
  (inner_extremal_nonempty β).image _

theorem Parameters.phaseImages_disjoint (p : Parameters) (β : BinaryWord) (A : p.History β)
    (w : Bool → Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ∀ b, ProbabilityWeights (w b))
    (hc : 0 < (p.historyLabeling β A).phaseAmplitude false (w false)) :
    Disjoint (p.phaseImage β A false (w false)) (p.phaseImage β A true (w true)) := by
  apply Set.disjoint_left.mpr
  rintro X ⟨W,hW,hWX⟩ ⟨Z,hZ,hZX⟩
  have hf := (p.phaseMap_test_coordinates β A false (w false) (hw false) W hW.1).1
  have ht := (p.phaseMap_test_coordinates β A true (w true) (hw true) Z hZ.1).2
  rw [hWX] at hf
  rw [hZX] at ht
  simp only [Bool.not_true] at ht
  linarith

/-- Two actual compact disjoint extremal images with the exact common
positive pair of fixed test coordinates.  No exhaustion claim is made. -/
theorem Parameters.exists_extremal_phase_images (p : Parameters) (β : BinaryWord)
    (A : p.History β) :
    ∃ w : Bool → Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ,
    ∃ c : ℝ, 0 < c ∧
      (∀ b, ProbabilityWeights (w b) ∧
        (∀ q, ProbabilityWeights q → completedScore p A b q ≤ completedScore p A b (w b))) ∧
      (∀ b, IsCompact (p.phaseImage β A b (w b)) ∧
        (p.phaseImage β A b (w b)).Nonempty ∧
        p.phaseImage β A b (w b) ⊆ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ∧
        Nonempty (SetFamily.extremalProfiles (innerFamily β) ≃ₜ p.phaseImage β A b (w b))) ∧
      Disjoint (p.phaseImage β A false (w false)) (p.phaseImage β A true (w true)) ∧
      (∀ X ∈ p.phaseImage β A false (w false),
        (X (p.finiteTest false),X (p.finiteTest true)) = (c,0)) ∧
      (∀ X ∈ p.phaseImage β A true (w true),
        (X (p.finiteTest false),X (p.finiteTest true)) = (0,c)) := by
  obtain ⟨w,F,hw,_,_,_,hswap,_,_,_⟩ := ClockedExactDensity.exists_optimizers_exact_density.{0} p β A
  have hm b : ∀ q, ProbabilityWeights q → completedScore p A b q ≤ completedScore p A b (w b) := by
    intro q hq
    rw [(hw b).2.1]
    exact (hw b).2.2.1 q hq
  let c := (p.historyLabeling β A).phaseAmplitude false (w false)
  have hc : 0 < c := p.phaseAmplitude_pos_of_maximizer β A false (w false) (hw false).1 (hm false)
  refine ⟨w,c,hc,fun b => ⟨(hw b).1,hm b⟩,?_,
    p.phaseImages_disjoint β A w (fun b => (hw b).1) hc,?_,?_⟩
  · intro b
    exact ⟨p.phaseImage_compact β A b (w b),p.phaseImage_nonempty β A b (w b),
      p.phaseMap_extremal_image β A b (w b) (hw b).1 (hm b),
      ⟨p.maximizerPhaseHomeomorph β A b (w b) (hw b).1 (hm b)⟩⟩
  · rintro X ⟨W,hW,rfl⟩
    exact p.phaseMap_fixed_coordinates β A false (w false) (hw false).1 W hW.1
  · rintro X ⟨W,hW,rfl⟩
    rw [p.phaseMap_fixed_coordinates β A true (w true) (hw true).1 W hW.1]
    exact congrArg (fun x : ℝ => (0,x)) (p.phaseAmplitude_common β A w (hswap false) true)

end TuranUniversality.StructuralThree.ClockedFixedParameters
