module

public import TuranUniversality.StructuralThree.ClockedOrdinaryCompletion
public import TuranUniversality.StructuralThree.CanonicalDataWeights
public import TuranUniversality.StructuralThree.CompletedRoleRepetitions

@[expose] public section

/-! # Ordinary extremal profiles have genuinely diffuse rooted data

Start with ordinary uniform near-extremal hosts and apply the proved
same-carrier canonical completion.  Only root classes are collapsed.
The entire original profile is preserved in the limit, every data atom
still has weight exactly the reciprocal of the original order, and the
orders tend to infinity.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedUniformRootedSequence

open Density TuranUniversality.Computation ClockedFixedParameters Effective
  RootedCanonicalPresentation Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem exists_uniform_rooted_sequence (p : Parameters) (β : BinaryWord)
    (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β)) :
    ∃ (N : ℕ → ℕ) (θ : ∀ n,Fin (N n) → Option p.Roots)
      (H : ∀ n,RGraph (p.Roots ⊕ Data (θ n)) 3),
      (∀ n,0 < N n) ∧ Tendsto N atTop atTop ∧
      let x n := pushforwardWeight (collapse (θ n)) (fun _ : Fin (N n) => (N n : ℝ)⁻¹)
      (∀ n,RootedGraphPatterns.Free (p.rootedFamily β) (H n)) ∧
      (∀ n,ProbabilityWeights (x n)) ∧
      (∀ n,(Weighted.RootedModel.ofRGraph (H n)).rootTriples = Finset.univ.powersetCard 3) ∧
      (∀ n,ActualCodeCompletion.graph (codePairs p.scalar.codes) (H n) = H n) ∧
      (∀ n a,x n (.inr a) = (N n : ℝ)⁻¹) ∧
      Tendsto (fun n => (H n).edgePolynomial (x n)) atTop
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 W) := by
  classical
  obtain ⟨G,hpos,hfree,hsize,hprof,hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence (ClockedOrdinaryCompiler.family p β) W hW
  have hval : Tendsto (fun n => ((G n).2.edges.card : ℝ)/
      (Fintype.card (Fin (G n).1) : ℝ)^3) atTop
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) := by
    have h := hedge.div_const 6
    convert h using 1
    funext n
    rw [RGraph.oneEdge_homDensity]
    norm_num [Nat.factorial]
    ring
  obtain ⟨θ,H,hH,hroot,hcode,hx,hedit,hscore,hcoord⟩ :=
    ClockedOrdinaryCompletion.completed_edit_approximation p β
      (fun n => (G n).2) (fun n => familyHomFree_free _ _ (hfree n))
      (by simpa only [Fintype.card_fin] using hpos) atTop
      (by simpa only [Fintype.card_fin] using hsize) hval
  let x n := pushforwardWeight (collapse (θ n))
    (fun _ : Fin (G n).1 => ((G n).1 : ℝ)⁻¹)
  let K n := (H n).inverseImage (collapse (θ n))
  have hdiff := ClockedNearExtremal.homDensity_sub_tendsto_zero_of_edit
    (fun n => (G n).2) K (by simpa only [Fintype.card_fin] using hpos) atTop hedit
  refine ⟨fun n => (G n).1,θ,H,hpos,hsize,hH,?_,hroot,hcode,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using hx
  · intro n a
    simpa only [Fintype.card_fin] using CanonicalDataWeights.uniform_data_weight (θ n) a
  · simpa only [Fintype.card_fin] using hscore
  · apply tendsto_pi_nhds.mpr
    intro A
    have ht := ((tendsto_pi_nhds.mp hprof) A).sub (hdiff A)
    change Tendsto (fun n => A.2.homDensity (G n).2 -
      (A.2.homDensity (G n).2 - A.2.homDensity (K n))) atTop (𝓝 (W A - 0)) at ht
    have he (n) : A.2.homDensity (K n) = A.2.weightedHomDensity (H n) (x n) := by
      simpa only [x,K,Fintype.card_fin] using hcoord n A
    simpa only [sub_sub_cancel,sub_zero,he,SetFamily.weightedProfile] using ht

universe u

theorem reservoirSquares_tendsto_zero (p : Parameters)
    {Core : Type u} [Fintype Core] [DecidableEq Core]
    (N : ℕ → ℕ) (θ : ∀ n,Fin (N n) → Option p.Roots)
    (hN : ∀ n,0 < N n) (hsize : Tendsto N atTop atTop)
    (ρ : ∀ n,p.Roots ⊕ Data (θ n) → CompletedProfile.Coord p.Roots Core p.PhysicalKinds)
    (hroot : ∀ n r,ρ n (.inl r) = .inl r) :
    Tendsto (fun n => WeightedRestrictedCollisions.squareMass
      (RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles)
      (pushforwardWeight (collapse (θ n)) (fun _ : Fin (N n) => (N n : ℝ)⁻¹)))
      atTop (𝓝 0) := by
  have hS n r : Sum.inl r ∉ RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles := by
    simp [RoleTemplateGraph.collisionSet,hroot]
  simpa only [Fintype.card_fin] using CanonicalDataWeights.squareMass_tendsto_zero θ
    (fun n => RoleTemplateGraph.collisionSet (ρ n) CompletedRolePattern.reservoirRoles) hS
    (by simpa only [Fintype.card_fin] using hN) atTop
    (by simpa only [Fintype.card_fin] using hsize)

end TuranUniversality.StructuralThree.ClockedUniformRootedSequence
