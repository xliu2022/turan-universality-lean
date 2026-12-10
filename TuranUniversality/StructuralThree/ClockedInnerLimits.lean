module

public import TuranUniversality.StructuralThree.ClockedInnerRigidity
public import TuranUniversality.StructuralThree.ClockedClosedCore
public import TuranUniversality.Structural.ExtremalProfiles
public import TuranUniversality.Effective.GraphCodeSingleton

@[expose] public section

/-! # The unchanged original inner graphs have extremal limits

Active-first rigidity and a fixed lower bound on their original total
mass force their genuine normalized coefficients to the inner Turán
density.  Every convergent full profile of these unchanged inner graphs
therefore belongs to the whole ordinary inner extremal space.
-/

namespace TuranUniversality.StructuralThree.ClockedInnerLimits

open scoped BigOperators Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit ProtectedActiveNonneighbors

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

attribute [local irreducible] forbiddenCompiler

noncomputable def massFloor (p : Parameters) (β : BinaryWord) (F : ℝ) : ℝ :=
  (F-p.scalar.macroMaximum)/(2*ClockedCompletedUpper.innerCoefficient β)

theorem massFloor_pos (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < massFloor p β F :=
  div_pos (sub_pos.mpr hF) (mul_pos (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β))

universe u v
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hF hbound in
theorem deficit_at_floor {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F-(F-p.scalar.macroMaximum)/2 ≤ H.edgePolynomial x) :
    ClockedCompletedUpper.innerCoefficient β - ClockedRawLaw.actualCoefficient p H x ≤
      (F-H.edgePolynomial x)/(massFloor p β F)^3 ∧
    weightedNonadjacency (outer H) RootedRandomReduction.dataVertices ((endpointData H).image Sum.inr) x ≤
      (F-H.edgePolynomial x)/(2*ClockedCompletedUpper.innerCoefficient β*massFloor p β F) := by
  have hlow := ClockedInnerRigidity.mass_lower_of_near p β H hH F x hx hnear
  change massFloor p β F ≤ innerMass ((endpointData H).image Sum.inr) x at hlow
  have hp := massFloor_pos p β F hF
  have ha := hp.trans_le hlow
  have h := ClockedInnerRigidity.original_deficit p β H hH F hF.le hbound x hx ha
  have hgap : 0 ≤ F-H.edgePolynomial x := sub_nonneg.mpr
    (ClockedGlobalUpper.rooted_score_le p β F hF.le hbound H hH x hx)
  constructor
  · exact h.1.trans (div_le_div_of_nonneg_left hgap (pow_pos hp 3)
      (pow_le_pow_left₀ hp.le hlow 3))
  · exact h.2.trans (div_le_div_of_nonneg_left hgap
      (mul_pos (mul_pos (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β)) hp)
      (mul_le_mul_of_nonneg_left hlow
        (mul_nonneg (by norm_num) (ClockedCompletedUpper.innerCoefficient_pos β).le)))

variable {Index : Type v} {Data : Index → Type u}
  [∀ i, Fintype (Data i)] [∀ i, DecidableEq (Data i)]
  (H : ∀ i, RGraph (p.Roots ⊕ Data i) 3)
  (hH : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (H i))
  (x : ∀ i, p.Roots ⊕ Data i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))

include hF hbound hH hx in
theorem coefficient_tendsto (l : Filter Index)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 F)) :
    Tendsto (fun i => ClockedRawLaw.actualCoefficient p (H i) (x i)) l
      (𝓝 (ClockedCompletedUpper.innerCoefficient β)) := by
  have hnear : ∀ᶠ i in l, F-(F-p.scalar.macroMaximum)/2 ≤ (H i).edgePolynomial (x i) := by
    exact ((tendsto_order.mp hscore).1 _ (by linarith)).mono fun _ hi => hi.le
  have hgap : Tendsto (fun i => F-(H i).edgePolynomial (x i)) l (𝓝 (F-F)) :=
    tendsto_const_nhds.sub hscore
  have hupper : Tendsto (fun i => (F-(H i).edgePolynomial (x i))/(massFloor p β F)^3) l (𝓝 0) := by
    simpa only [sub_self, zero_div] using hgap.div_const ((massFloor p β F)^3)
  have hzero : Tendsto (fun i => ClockedCompletedUpper.innerCoefficient β -
      ClockedRawLaw.actualCoefficient p (H i) (x i)) l (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun i => ha.trans_le (sub_nonneg.mpr
        (ProtectedReducedBridge.innerCoefficient_le_density (decodeGraph (forbiddenCompiler β))
          (inner (H i)) (endpointData (H i)) (ClockedActiveRigidity.model p β (H i) (hH i)).endpoint.inner_edges
          (ClockedActiveRigidity.model p β (H i) (hH i)).endpoint.inner_free (x i) (hx i).1))
    · intro ε hε
      filter_upwards [hnear, (tendsto_order.mp hupper).2 ε hε] with i hi hiε
      exact (deficit_at_floor p β F hF hbound (H i) (hH i) (x i) (hx i) hi).1.trans_lt hiε
  have ht : Tendsto (fun i => ClockedCompletedUpper.innerCoefficient β -
      (ClockedCompletedUpper.innerCoefficient β - ClockedRawLaw.actualCoefficient p (H i) (x i)))
      l (𝓝 (ClockedCompletedUpper.innerCoefficient β - 0)) := tendsto_const_nhds.sub hzero
  simpa only [sub_sub_cancel, sub_zero] using ht

include hF hbound hH hx in
theorem nonneighbor_tendsto_zero (l : Filter Index)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 F)) :
    Tendsto (fun i => weightedNonadjacency (outer (H i)) RootedRandomReduction.dataVertices
      ((endpointData (H i)).image Sum.inr) (x i)) l (𝓝 0) := by
  have hnear : ∀ᶠ i in l, F-(F-p.scalar.macroMaximum)/2 ≤ (H i).edgePolynomial (x i) := by
    exact ((tendsto_order.mp hscore).1 _ (by linarith)).mono fun _ hi => hi.le
  have hgap : Tendsto (fun i => F-(H i).edgePolynomial (x i)) l (𝓝 (F-F)) :=
    tendsto_const_nhds.sub hscore
  have hupper : Tendsto (fun i => (F-(H i).edgePolynomial (x i))/
      (2*ClockedCompletedUpper.innerCoefficient β*massFloor p β F)) l (𝓝 0) := by
    simpa only [sub_self, zero_div] using
      hgap.div_const (2*ClockedCompletedUpper.innerCoefficient β*massFloor p β F)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (weightedNonadjacency_nonneg _ _ _ _ (hx i).1)
  · intro ε hε
    filter_upwards [hnear, (tendsto_order.mp hupper).2 ε hε] with i hi hiε
    exact (deficit_at_floor p β F hF hbound (H i) (hH i) (x i) (hx i) hi).2.trans_lt hiε

include hF hbound hH hx in
/-- The full original inner profile, rather than just its edge density,
lands in the ordinary inner extremal space. -/
theorem original_inner_limit_extremal (l : Filter Index) [l.NeBot]
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 F))
    (W : SetFamily.Profile 3)
    (hprofile : Tendsto (fun i => SetFamily.weightedProfile (inner (H i))
      (innerWeights ((endpointData (H i)).image Sum.inr) (x i))) l (𝓝 W)) :
    W ∈ SetFamily.extremalProfiles (GraphCodeSingleton.family (forbiddenCompiler β)) := by
  have hnear : ∀ᶠ i in l, F-(F-p.scalar.macroMaximum)/2 ≤ (H i).edgePolynomial (x i) := by
    exact ((tendsto_order.mp hscore).1 _ (by linarith)).mono fun _ hi => hi.le
  have hfree : W ∈ SetFamily.freeLimitProfiles
      (GraphCodeSingleton.family (forbiddenCompiler β) : Set (FiniteGraph 3)) := by
    apply (SetFamily.isCompact_freeLimitProfiles _).isClosed.mem_of_tendsto hprofile
    filter_upwards [hnear] with i hi
    have ha : 0 < innerMass ((endpointData (H i)).image Sum.inr) (x i) :=
      (massFloor_pos p β F hF).trans_le
        (ClockedInnerRigidity.mass_lower_of_near p β (H i) (hH i) F (x i) (hx i) hi)
    have hp := innerWeights_probability ((endpointData (H i)).image Sum.inr) (x i) (fun a _ => (hx i).1 a) ha
    refine ⟨SetFamily.isLimitProfile_weighted _ _ hp, ?_⟩
    intro A hA
    have hf := (GraphCodeSingleton.homFree_iff (forbiddenCompiler β) (inner (H i))).mpr
      (ClockedActiveRigidity.model p β (H i) (hH i)).endpoint.inner_free
    exact A.2.weightedHomDensity_eq_zero_of_homFree _ (hf A hA) _
  refine ⟨hfree, ?_⟩
  have hκ := (coefficient_tendsto p β F hF hbound H hH x hx l hscore).const_mul 6
  have he : Tendsto (fun i => SetFamily.weightedProfile (inner (H i))
      (innerWeights ((endpointData (H i)).image Sum.inr) (x i)) (SetFamily.edgeTest 3)) l
      (𝓝 (6*ClockedCompletedUpper.innerCoefficient β)) := by
    convert hκ using 1
    funext i
    change (RGraph.oneEdge 3).weightedHomDensity (inner (H i)) _ = _
    rw [RGraph.weightedHomDensity_oneEdge]
    norm_num [ClockedRawLaw.actualCoefficient, StructuralThree.innerCoefficient]
  have heq := tendsto_nhds_unique ((tendsto_pi_nhds.mp hprofile) (SetFamily.edgeTest 3)) he
  change W (SetFamily.edgeTest 3) = familyTuranDensity (GraphCodeSingleton.family (forbiddenCompiler β))
  rw [heq, GraphCodeSingleton.density_eq]
  unfold ClockedCompletedUpper.innerCoefficient
  ring

/-- The actual halting density supplies the common upper bound used above. -/
theorem actual_density_bound (A : History p β) :
    DecoratedUpperBound.{u} p β (ClockedClosedCore.densityScore p β) :=
  decorated_bound_of_completed p β A (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A).le
    (fun phase w hw => ClockedClosedCore.completed_le_densityScore p β A phase w hw)

include hH hx in
theorem original_inner_limit_extremal_at_density (A : History p β) (l : Filter Index) [l.NeBot]
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 (ClockedClosedCore.densityScore p β)))
    (W : SetFamily.Profile 3)
    (hprofile : Tendsto (fun i => SetFamily.weightedProfile (inner (H i))
      (innerWeights ((endpointData (H i)).image Sum.inr) (x i))) l (𝓝 W)) :
    W ∈ SetFamily.extremalProfiles (GraphCodeSingleton.family (forbiddenCompiler β)) :=
  original_inner_limit_extremal p β (ClockedClosedCore.densityScore p β)
    (ClockedClosedCore.macro_lt_densityScore p β A) (actual_density_bound p β A)
    H hH x hx l hscore W hprofile

end TuranUniversality.StructuralThree.ClockedInnerLimits
