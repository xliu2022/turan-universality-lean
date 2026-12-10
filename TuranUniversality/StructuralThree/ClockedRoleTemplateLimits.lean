module

public import TuranUniversality.StructuralThree.CompletedRoleRepetitions
public import TuranUniversality.StructuralThree.RoleTemplateProfiles
public import TuranUniversality.StructuralThree.RoleTemplateInnerFiber
public import TuranUniversality.StructuralThree.ClockedPhaseObservables
public import TuranUniversality.StructuralThree.ClockedInnerLimits

@[expose] public section

/-! # Whole-inner phase-image readout from an actual original template

The repeatable roles are computed from the literal accepting core.  An
actual same-carrier template approximation, convergent role masses, and
vanishing reservoir collision mass determine the entire ordinary profile.
For an original rooted near-extremal sequence, active-first rigidity
supplies the inner extremal-space conclusion and positive payload mass.
Constructing the original role partition and its edit approximation is a
separate combinatorial assertion.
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

universe u v

noncomputable def Parameters.historyRoleTemplate (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) {V : Type u} [Fintype V] [DecidableEq V]
    (ρ : V → ProfileCoord A) (J : RGraph V 3) : RGraph V 3 :=
  RoleTemplateGraph.graph (p.historyRolePattern β A phase) (Sum.inr (Sum.inl payload)) ρ J

variable (p : Parameters) (β : BinaryWord) (A : p.History β) (phase : Bool)
  {Index : Type v} {V : Index → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (ρ : ∀ i, V i → ProfileCoord A) (J G : ∀ i, RGraph (V i) 3)
  (x : ∀ i, V i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))

include hx in
theorem Parameters.original_profile_tendsto_phaseMap (l : Filter Index)
    (w : ProfileCoord A → ℝ) (W : SetFamily.Profile 3)
    (hmass : ∀ᶠ i in l, 0 < pushforwardWeight (ρ i) (x i) (Sum.inr (Sum.inl payload)))
    (hm : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) l (𝓝 w))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i)
      (RoleTemplateWeights.innerWeights (ρ i) (Sum.inr (Sum.inl payload)) (x i))) l (𝓝 W))
    (hsmall : Tendsto (fun i => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ i) CompletedRolePattern.reservoirRoles) (x i)) l (𝓝 0))
    (hedit : Tendsto (fun i => ((G i).edgeSymmDifference
      (p.historyRoleTemplate β A phase (ρ i) (J i))).edgePolynomial (x i)) l (𝓝 0)) :
    Tendsto (fun i => SetFamily.weightedProfile (G i) (x i)) l (𝓝 (p.phaseMap β A phase w W)) :=
  RoleTemplateProfiles.original_profile_tendsto (p.historyRolePattern β A phase)
    (Sum.inr (Sum.inl payload)) CompletedRolePattern.reservoirRoles
    (CompletedRolePattern.pattern_repeatOnly (p.historyCore β A phase))
    ρ J x hx G l w W hmass hm hW hsmall hedit

include hx in
theorem Parameters.original_limit_mem_phaseImage (l : Filter Index) [l.NeBot]
    (w : ProfileCoord A → ℝ) (W Q : SetFamily.Profile 3)
    (hWext : W ∈ SetFamily.extremalProfiles (innerFamily β))
    (hmass : ∀ᶠ i in l, 0 < pushforwardWeight (ρ i) (x i) (Sum.inr (Sum.inl payload)))
    (hm : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) l (𝓝 w))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i)
      (RoleTemplateWeights.innerWeights (ρ i) (Sum.inr (Sum.inl payload)) (x i))) l (𝓝 W))
    (hsmall : Tendsto (fun i => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ i) CompletedRolePattern.reservoirRoles) (x i)) l (𝓝 0))
    (hedit : Tendsto (fun i => ((G i).edgeSymmDifference
      (p.historyRoleTemplate β A phase (ρ i) (J i))).edgePolynomial (x i)) l (𝓝 0))
    (hQ : Tendsto (fun i => SetFamily.weightedProfile (G i) (x i)) l (𝓝 Q)) :
    Q ∈ p.phaseImage β A phase w := by
  have ht := p.original_profile_tendsto_phaseMap β A phase ρ J G x hx l w W hmass hm hW hsmall hedit
  have he := tendsto_nhds_unique hQ ht
  exact ⟨W,hWext,he.symm⟩

end ClockedFixedParameters

namespace ClockedRoleTemplateLimits

open Weighted Density CompletedProfile CylinderPhysicalModel ClockedCompletedUpper
  TuranUniversality.Computation Effective Filter ClockedFixedParameters RootedGraphSplit
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

universe u v
variable (p : Parameters) (β : BinaryWord) (A : p.History β) (phase : Bool)
  {Index : Type v} {Data : Index → Type u}
  [∀ i, Fintype (Data i)] [∀ i, DecidableEq (Data i)]
  (H : ∀ i, RGraph (p.Roots ⊕ Data i) 3)
  (hH : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (H i))
  (x : ∀ i, p.Roots ⊕ Data i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))
  (ρ : ∀ i, p.Roots ⊕ Data i → ProfileCoord A)
  (hpayload : ∀ i v, ρ i v = Sum.inr (Sum.inl payload) ↔
    v ∈ (endpointData (H i)).image Sum.inr)

include hH hx hpayload in
/-- Once the actual original role partition and template editing are
constructed, the original whole profile lies in the corresponding actual
phase image. Inner extremality and positive payload mass are derived from
the genuine ordinary density, rather than assumed. -/
theorem original_limit_mem_phaseImage (l : Filter Index) [l.NeBot]
    (w : ProfileCoord A → ℝ) (W Q : SetFamily.Profile 3)
    (hscore : Tendsto (fun i => (H i).edgePolynomial (x i)) l (𝓝 (ClockedClosedCore.densityScore p β)))
    (hm : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) l (𝓝 w))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (inner (H i))
      (StructuralThree.innerWeights ((endpointData (H i)).image Sum.inr) (x i))) l (𝓝 W))
    (hsmall : Tendsto (fun i => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ i) CompletedRolePattern.reservoirRoles) (x i)) l (𝓝 0))
    (hedit : Tendsto (fun i => ((H i).edgeSymmDifference
      (p.historyRoleTemplate β A phase (ρ i) (inner (H i)))).edgePolynomial (x i)) l (𝓝 0))
    (hQ : Tendsto (fun i => SetFamily.weightedProfile (H i) (x i)) l (𝓝 Q)) :
    Q ∈ p.phaseImage β A phase w := by
  have hF := ClockedClosedCore.macro_lt_densityScore p β A
  have hnear : ∀ᶠ i in l, ClockedClosedCore.densityScore p β -
      (ClockedClosedCore.densityScore p β-p.scalar.macroMaximum)/2 ≤ (H i).edgePolynomial (x i) :=
    ((tendsto_order.mp hscore).1 _ (by linarith)).mono (fun _ h => h.le)
  have hmass : ∀ᶠ i in l, 0 < pushforwardWeight (ρ i) (x i) (Sum.inr (Sum.inl payload)) := by
    filter_upwards [hnear] with i hi
    rw [RoleTemplateInnerFiber.mass_eq _ _ _ _ (hpayload i)]
    exact (ClockedInnerLimits.massFloor_pos p β (ClockedClosedCore.densityScore p β) hF).trans_le
      (ClockedInnerRigidity.mass_lower_of_near p β (H i) (hH i)
        (ClockedClosedCore.densityScore p β) (x i) (hx i) hi)
  have hw' : Tendsto (fun i => SetFamily.weightedProfile (inner (H i))
      (RoleTemplateWeights.innerWeights (ρ i) (Sum.inr (Sum.inl payload)) (x i))) l (𝓝 W) := by
    simpa only [RoleTemplateInnerFiber.weights_eq _ _ _ _ (hpayload _)] using hW
  have hWext := ClockedInnerLimits.original_inner_limit_extremal_at_density p β H hH x hx A l hscore W hW
  exact p.original_limit_mem_phaseImage β A phase ρ (fun i => inner (H i)) H x hx l w W Q
    hWext hmass hm hw' hsmall hedit hQ

end ClockedRoleTemplateLimits
end TuranUniversality.StructuralThree
