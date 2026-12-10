module

public import TuranUniversality.StructuralThree.ClockedRoleTemplateCompactness
public import TuranUniversality.StructuralThree.ClockedOptimizers

@[expose] public section

/-! # Actual template editing alone determines the optimal phase image

Role masses are not supplied as a convergent optimizing sequence. Compactness
of the fixed finite simplex produces a limit. The original extremal edge
coordinate and the entire inner extremal profile then force this limit to
be the already proved unique phase optimizer.
-/

namespace TuranUniversality.StructuralThree.ClockedTemplateExtremalReadout

open Weighted Density CompletedProfile CylinderPhysicalModel ClockedCompletedUpper
  TuranUniversality.Computation Effective Filter ClockedFixedParameters RootedGraphSplit
open scoped BigOperators Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

variable (p : Parameters) (β : BinaryWord) (A : History p β)

theorem weights_eq_optimizer (phase : Bool) (w : ProfileCoord A → ℝ)
    (hw : ProbabilityWeights w) (Q : SetFamily.Profile 3)
    (hQ : Q ∈ p.phaseImage β A phase w)
    (hedge : Q (SetFamily.edgeTest 3) = 6 * ClockedClosedCore.densityScore p β) :
    w = ClockedOptimizers.optimizer p β A phase := by
  obtain ⟨W,hW,hWQ⟩ := hQ
  have hk : W (SetFamily.edgeTest 3)/6 = ClockedCompletedUpper.innerCoefficient β := by
    change W (SetFamily.edgeTest 3)/6 = turanDensity (decodeGraph (forbiddenCompiler β))/6
    rw [hW.2]
    exact congrArg (fun x : ℝ => x/6) (GraphCodeSingleton.density_eq (forbiddenCompiler β))
  have he := p.phaseMap_edge β A phase w hw W hW.1
  rw [hk,hWQ,hedge] at he
  change 6 * ClockedClosedCore.densityScore p β = 6 * completedScore p A phase w at he
  have hs : completedScore p A phase w = ClockedClosedCore.densityScore p β := by linarith
  apply ClockedOptimizers.unique p β A phase w hw
  intro v hv
  rw [hs]
  exact ClockedClosedCore.completed_le_densityScore p β A phase v hv

universe u
variable {Data : ℕ → Type u} [∀ n,Fintype (Data n)] [∀ n,DecidableEq (Data n)]
  (H : ∀ n,RGraph (p.Roots ⊕ Data n) 3)
  (hH : ∀ n,RootedGraphPatterns.Free (p.rootedFamily β) (H n))
  (x : ∀ n,p.Roots ⊕ Data n → ℝ) (hx : ∀ n,ProbabilityWeights (x n))
  (hscore : Tendsto (fun n => (H n).edgePolynomial (x n)) atTop
    (𝓝 (ClockedClosedCore.densityScore p β)))
  (ρ : ∀ n,p.Roots ⊕ Data n → ProfileCoord A)
  (hpayload : ∀ n v,ρ n v = Sum.inr (Sum.inl payload) ↔
    v ∈ (endpointData (H n)).image Sum.inr)

include hscore in
theorem edge_of_original_limit (Q : SetFamily.Profile 3)
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    Q (SetFamily.edgeTest 3) = 6 * ClockedClosedCore.densityScore p β := by
  have ht := (tendsto_pi_nhds.mp hQ) (SetFamily.edgeTest 3)
  change Tendsto (fun n => (RGraph.oneEdge 3).weightedHomDensity (H n) (x n)) atTop
    (𝓝 (Q (SetFamily.edgeTest 3))) at ht
  simp only [RGraph.weightedHomDensity_oneEdge] at ht
  norm_num only [Nat.factorial,Nat.cast_ofNat] at ht
  exact tendsto_nhds_unique ht (hscore.const_mul 6)

include hH hx hscore hpayload in
/-- Same-carrier template editing and diffuse reservoir vertices imply
membership in one of the two full inner-extremal phase images. No role
mass convergence or preselected inner limit appears as a premise. -/
theorem original_limit_mem_optimal_phase (phase : ℕ → Bool) (Q : SetFamily.Profile 3)
    (hsmall : Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) (x n)) atTop (𝓝 0))
    (hedit : Tendsto (fun n => ((H n).edgeSymmDifference
      (p.historyRoleTemplate β A (phase n) (ρ n) (inner (H n)))).edgePolynomial (x n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    ∃ b,Q ∈ p.phaseImage β A b (ClockedOptimizers.optimizer p β A b) := by
  obtain ⟨b,φ,hφ,hphase⟩ := ClockedRoleTemplateCompactness.exists_fixed_phase_subsequence phase
  let m (n : ℕ) : ProfileCoord A → ℝ := pushforwardWeight (ρ (φ n)) (x (φ n))
  have hmprob (n : ℕ) : ProbabilityWeights (m n) := pushforwardWeight_probability _ _ (hx (φ n))
  obtain ⟨w,hw,ψ,hψ,hm⟩ := probabilityWeights_isCompact.tendsto_subseq'
    (Eventually.of_forall hmprob).frequently
  let f : ℕ → ℕ := φ ∘ ψ
  have hf : StrictMono f := hφ.comp hψ
  have hedit' : Tendsto (fun n => ((H (f n)).edgeSymmDifference
      (p.historyRoleTemplate β A b (ρ (f n)) (inner (H (f n))))).edgePolynomial (x (f n)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,f,hphase] using hedit.comp hf.tendsto_atTop
  have hm' : Tendsto (fun n => pushforwardWeight (ρ (f n)) (x (f n))) atTop (𝓝 w) := hm
  have hmem := ClockedRoleTemplateCompactness.original_limit_mem_phaseImage p β A
    (fun n => H (f n)) (fun n => hH (f n)) (fun n => x (f n)) (fun n => hx (f n))
    (hscore.comp hf.tendsto_atTop) (fun n => ρ (f n)) (fun n => hpayload (f n))
    b w Q hm' (hsmall.comp hf.tendsto_atTop) hedit' (hQ.comp hf.tendsto_atTop)
  have hwopt := weights_eq_optimizer p β A b w hw Q hmem
    (edge_of_original_limit p β H x hscore Q hQ)
  exact ⟨b,hwopt ▸ hmem⟩

include hH hx hscore hpayload in
theorem original_limit_mem_two_optimal_images (phase : ℕ → Bool) (Q : SetFamily.Profile 3)
    (hsmall : Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) (x n)) atTop (𝓝 0))
    (hedit : Tendsto (fun n => ((H n).edgeSymmDifference
      (p.historyRoleTemplate β A (phase n) (ρ n) (inner (H n)))).edgePolynomial (x n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 Q)) :
    Q ∈ p.phaseImage β A false (ClockedOptimizers.optimizer p β A false) ∪
      p.phaseImage β A true (ClockedOptimizers.optimizer p β A true) := by
  obtain ⟨b,hb⟩ := original_limit_mem_optimal_phase p β A H hH x hx hscore ρ hpayload
    phase Q hsmall hedit hQ
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

end TuranUniversality.StructuralThree.ClockedTemplateExtremalReadout
