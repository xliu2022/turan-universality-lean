module

public import TuranUniversality.StructuralThree.ClockedRoleTemplateLimits
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-! # Compact whole-inner readout of actual original template sequences

No convergent inner subsequence is supplied as an assumption.  The full
original normalized inner graphs lie eventually in the compact free
profile space, and every selected limit is actually inner-extremal.
A finite phase selection then turns same-carrier template editing and
convergent role masses into membership in one of the two actual phase
images.  Construction of that original template editing remains a separate
combinatorial obligation.
-/

namespace TuranUniversality.StructuralThree.ClockedRoleTemplateCompactness

open Weighted Density CompletedProfile CylinderPhysicalModel ClockedCompletedUpper
  TuranUniversality.Computation Effective Filter ClockedFixedParameters RootedGraphSplit
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

universe u
variable (p : Parameters) (β : BinaryWord) (A : p.History β)
  {Data : ℕ → Type u} [∀ n, Fintype (Data n)] [∀ n, DecidableEq (Data n)]
  (H : ∀ n, RGraph (p.Roots ⊕ Data n) 3)
  (hH : ∀ n, RootedGraphPatterns.Free (p.rootedFamily β) (H n))
  (x : ∀ n, p.Roots ⊕ Data n → ℝ) (hx : ∀ n, ProbabilityWeights (x n))
  (hscore : Tendsto (fun n => (H n).edgePolynomial (x n)) atTop
    (𝓝 (ClockedClosedCore.densityScore p β)))

include A hH hx hscore in
theorem eventually_inner_mem_free : ∀ᶠ n in atTop,
    SetFamily.weightedProfile (inner (H n))
      (StructuralThree.innerWeights ((endpointData (H n)).image Sum.inr) (x n)) ∈
        SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3)) := by
  have hF := ClockedClosedCore.macro_lt_densityScore p β A
  have hnear : ∀ᶠ n in atTop, ClockedClosedCore.densityScore p β -
      (ClockedClosedCore.densityScore p β-p.scalar.macroMaximum)/2 ≤ (H n).edgePolynomial (x n) :=
    ((tendsto_order.mp hscore).1 _ (by linarith)).mono (fun _ h => h.le)
  filter_upwards [hnear] with n hn
  have ha : 0 < innerMass ((endpointData (H n)).image Sum.inr) (x n) :=
    (ClockedInnerLimits.massFloor_pos p β (ClockedClosedCore.densityScore p β) hF).trans_le
      (ClockedInnerRigidity.mass_lower_of_near p β (H n) (hH n)
        (ClockedClosedCore.densityScore p β) (x n) (hx n) hn)
  have hp := innerWeights_probability ((endpointData (H n)).image Sum.inr) (x n)
    (fun v _ => (hx n).1 v) ha
  refine ⟨SetFamily.isLimitProfile_weighted _ _ hp, ?_⟩
  intro B hB
  have hf := (GraphCodeSingleton.homFree_iff (forbiddenCompiler β) (inner (H n))).mpr
    (ClockedActiveRigidity.model p β (H n) (hH n)).endpoint.inner_free
  exact B.2.weightedHomDensity_eq_zero_of_homFree _ (hf B hB) _

include A hH hx hscore in
/-- Every actual original near-extremal sequence has a whole-inner
subsequence in the ordinary inner extremal space. -/
theorem exists_inner_extremal_subsequence :
    ∃ W ∈ SetFamily.extremalProfiles (innerFamily β),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n =>
        SetFamily.weightedProfile (inner (H (φ n)))
          (StructuralThree.innerWeights ((endpointData (H (φ n))).image Sum.inr) (x (φ n))))
        atTop (𝓝 W) := by
  obtain ⟨W, _, φ, hφ, hW⟩ :=
    (SetFamily.isCompact_freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))).tendsto_subseq'
      (eventually_inner_mem_free p β A H hH x hx hscore).frequently
  refine ⟨W, ?_, φ, hφ, hW⟩
  exact ClockedInnerLimits.original_inner_limit_extremal_at_density p β
    (fun n => H (φ n)) (fun n => hH (φ n)) (fun n => x (φ n)) (fun n => hx (φ n))
    A atTop (hscore.comp hφ.tendsto_atTop) W hW

variable (ρ : ∀ n, p.Roots ⊕ Data n → ProfileCoord A)
  (hpayload : ∀ n v, ρ n v = Sum.inr (Sum.inl payload) ↔
    v ∈ (endpointData (H n)).image Sum.inr)

include hH hx hscore hpayload in
theorem original_limit_mem_phaseImage (phase : Bool) (w : ProfileCoord A → ℝ)
    (Q : SetFamily.Profile 3)
    (hm : Tendsto (fun n => pushforwardWeight (ρ n) (x n)) atTop (𝓝 w))
    (hsmall : Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) (x n)) atTop (𝓝 0))
    (hedit : Tendsto (fun n => ((H n).edgeSymmDifference
      (p.historyRoleTemplate β A phase (ρ n) (inner (H n)))).edgePolynomial (x n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    Q ∈ p.phaseImage β A phase w := by
  obtain ⟨W, _, φ, hφ, hW⟩ := exists_inner_extremal_subsequence p β A H hH x hx hscore
  exact ClockedRoleTemplateLimits.original_limit_mem_phaseImage p β A phase
    (fun n => H (φ n)) (fun n => hH (φ n)) (fun n => x (φ n)) (fun n => hx (φ n))
    (fun n => ρ (φ n)) (fun n => hpayload (φ n)) atTop w W Q
    (hscore.comp hφ.tendsto_atTop) (hm.comp hφ.tendsto_atTop) hW
    (hsmall.comp hφ.tendsto_atTop) (hedit.comp hφ.tendsto_atTop) (hQ.comp hφ.tendsto_atTop)

/-- Extract a literal fixed phase; no continuity of a phase selector is
needed. -/
theorem exists_fixed_phase_subsequence (phase : ℕ → Bool) :
    ∃ b : Bool, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, phase (φ n) = b := by
  have hf : ∃ᶠ n in atTop, ∃ b : Bool, phase n = b :=
    (Eventually.of_forall (fun n => ⟨phase n,rfl⟩)).frequently
  obtain ⟨b,hb⟩ := Filter.frequently_exists.mp hf
  obtain ⟨φ,hφ,hphase⟩ := extraction_of_frequently_atTop hb
  exact ⟨b,φ,hφ,hphase⟩

include hH hx hscore hpayload in
/-- Varying actual phases may be selected after constructing the original
role partitions.  Whole-inner compactness removes every inner-limit
assumption, leaving only the real role masses and editing estimates. -/
theorem exists_phase_of_original_limit (phase : ℕ → Bool)
    (w : Bool → ProfileCoord A → ℝ) (Q : SetFamily.Profile 3)
    (hm : Tendsto (fun n => dist (pushforwardWeight (ρ n) (x n)) (w (phase n))) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) (x n)) atTop (𝓝 0))
    (hedit : Tendsto (fun n => ((H n).edgeSymmDifference
      (p.historyRoleTemplate β A (phase n) (ρ n) (inner (H n)))).edgePolynomial (x n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    ∃ b, Q ∈ p.phaseImage β A b (w b) := by
  obtain ⟨b,φ,hφ,hphase⟩ := exists_fixed_phase_subsequence phase
  have hm' : Tendsto (fun n => pushforwardWeight (ρ (φ n)) (x (φ n))) atTop (𝓝 (w b)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def,hphase] using hm.comp hφ.tendsto_atTop
  have hedit' : Tendsto (fun n => ((H (φ n)).edgeSymmDifference
      (p.historyRoleTemplate β A b (ρ (φ n)) (inner (H (φ n))))).edgePolynomial (x (φ n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,hphase] using hedit.comp hφ.tendsto_atTop
  exact ⟨b,original_limit_mem_phaseImage p β A (fun n => H (φ n)) (fun n => hH (φ n))
    (fun n => x (φ n)) (fun n => hx (φ n)) (hscore.comp hφ.tendsto_atTop)
    (fun n => ρ (φ n)) (fun n => hpayload (φ n)) b (w b) Q hm'
    (hsmall.comp hφ.tendsto_atTop) hedit' (hQ.comp hφ.tendsto_atTop)⟩

include hH hx hscore hpayload in
theorem original_limit_mem_two_phase_images (phase : ℕ → Bool)
    (w : Bool → ProfileCoord A → ℝ) (Q : SetFamily.Profile 3)
    (hm : Tendsto (fun n => dist (pushforwardWeight (ρ n) (x n)) (w (phase n))) atTop (𝓝 0))
    (hsmall : Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) (x n)) atTop (𝓝 0))
    (hedit : Tendsto (fun n => ((H n).edgeSymmDifference
      (p.historyRoleTemplate β A (phase n) (ρ n) (inner (H n)))).edgePolynomial (x n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    Q ∈ p.phaseImage β A false (w false) ∪ p.phaseImage β A true (w true) := by
  obtain ⟨b,hb⟩ := exists_phase_of_original_limit p β A H hH x hx hscore ρ hpayload phase w Q
    hm hsmall hedit hQ
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

end TuranUniversality.StructuralThree.ClockedRoleTemplateCompactness
