module

public import TuranUniversality.StructuralThree.CompletedRoleSubstitution
public import TuranUniversality.StructuralThree.ClockedReadbackRecovery
public import TuranUniversality.StructuralThree.RoleSubstitutionFreeLimits
public import TuranUniversality.Effective.ClockedOrdinaryCompiler
public import TuranUniversality.Effective.GraphCodeSingleton

@[expose] public section

/-! # Actual continuous phase maps on the entire ordinary inner limit space

The role pattern is the finite pattern of the actual accepting-history
core.  Its finite graphs are inverse images of genuine legal ordinary
models, and all inner free profiles are realized by those models.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  TuranUniversality.Computation Effective Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

attribute [local irreducible] forbiddenCompiler

noncomputable def innerFamily (β : BinaryWord) : Finset (FiniteGraph 3) :=
  GraphCodeSingleton.family (forbiddenCompiler β)

noncomputable def Parameters.historyRolePattern (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) := CompletedRolePattern.pattern (p.historyCore β A phase)

noncomputable def Parameters.phaseMap (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (W : SetFamily.Profile 3) : SetFamily.Profile 3 :=
  RoleSubstitution.phaseMap (p.historyRolePattern β A phase) (Sum.inr (Sum.inl payload)) w W

theorem Parameters.continuous_phaseMap (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    Continuous (p.phaseMap β A phase w) :=
  (RoleSubstitution.continuous_phaseMap (p.historyRolePattern β A phase)
    (Sum.inr (Sum.inl payload))).comp (continuous_const.prodMk continuous_id)

theorem Parameters.historyRoleGraph_free (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (J : FiniteGraph 3) (hpos : 0 < J.1)
    (hJ : familyHomFree (innerFamily β) J.2) :
    familyHomFree (ClockedOrdinaryCompiler.family p β)
      (RoleSubstitution.graph (p.historyRolePattern β A phase) (Sum.inr (Sum.inl payload)) J.2) := by
  have hj : (decodeGraph (forbiddenCompiler β)).HomFree J.2 := by
    exact (GraphCodeSingleton.homFree_iff (forbiddenCompiler β) J.2).mp hJ
  have hh := p.historySubstitution_free β A phase J.1 J.2 ⟨0,hpos⟩ hj
  have hf := ClockedOrdinaryCompiler.rooted_homFree p β _ hh
  rw [Parameters.historyRolePattern,CompletedRoleSubstitution.graph_eq_inverseImage]
  exact familyHomFree_of_hom _ _ _ (RGraph.inverseImage_projection _ _) hf

/-- Every inner free limit is sent to an ordinary free limit for the actual
primitive-recursive output family. -/
theorem Parameters.phaseMap_free (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    p.phaseMap β A phase w W ∈
      SetFamily.freeLimitProfiles (ClockedOrdinaryCompiler.family p β : Set (FiniteGraph 3)) :=
  RoleSubstitution.phaseMap_free_of_models (p.historyRolePattern β A phase)
    (Sum.inr (Sum.inl payload)) (ClockedOrdinaryCompiler.family p β) (innerFamily β) w hw
    (p.historyRoleGraph_free β A phase) W hW

theorem Parameters.historyRoleProfile_uniform_eq_approx (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool) (J : FiniteGraph 3) (hpos : 0 < J.1)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    SetFamily.weightedProfile
      (RoleSubstitution.graph (p.historyRolePattern β A phase) (Sum.inr (Sum.inl payload)) J.2)
      (fun v => w v.1 * (J.1 : ℝ)⁻¹) =
      p.readbackApproxProfile β A phase J.1 J.2 w (fun _ => (J.1 : ℝ)⁻¹) := by
  have ha : ∑ _ : Fin J.1, (J.1 : ℝ)⁻¹ = 1 := by simp [ne_of_gt hpos]
  have hh := CompletedRoleSubstitution.weightedProfile (p.historyCore β A phase) payload
    J.2 w (fun _ => (J.1 : ℝ)⁻¹) ha
  rw [CompletedRoleWeights.substitutionWeights_uniform] at hh
  exact hh

theorem Parameters.approx_profile_tendsto (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (G : ℕ → FiniteGraph 3) (hpos : ∀ n, 0 < (G n).1)
    (hsize : Tendsto (fun n => (G n).1) atTop atTop)
    (W : SetFamily.Profile 3) (hW : Tendsto (fun n => SetFamily.profile (G n)) atTop (𝓝 W)) :
    Tendsto (fun n => p.readbackApproxProfile β A phase (G n).1 (G n).2 w
      (fun _ => ((G n).1 : ℝ)⁻¹)) atTop (𝓝 (p.phaseMap β A phase w W)) := by
  let a : (n : ℕ) → Fin (G n).1 → ℝ := fun n _ => ((G n).1 : ℝ)⁻¹
  have ha (n : ℕ) : ProbabilityWeights (a n) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
    simp [a,ne_of_gt (hpos n)]
  have hsmall : Tendsto (fun n => ∑ v, (a n v)^2) atTop (𝓝 0) := by
    have he (n : ℕ) : (∑ v, (a n v)^2) = ((G n).1 : ℝ)⁻¹ := by
      have hn : ((G n).1 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hpos n)
      simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    simp_rw [he]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  have hweighted : Tendsto (fun n => SetFamily.weightedProfile (G n).2 (a n)) atTop (𝓝 W) := by
    simpa only [a,SetFamily.weightedProfile_uniform] using hW
  have ht := RoleSubstitution.profile_tendsto (p.historyRolePattern β A phase)
    (Sum.inr (Sum.inl payload)) (fun n => (G n).2) (fun _ => w) a (fun _ => hw) ha
    atTop w W tendsto_const_nhds hweighted hsmall
  exact ht.congr' (Eventually.of_forall (fun n =>
    p.historyRoleProfile_uniform_eq_approx β A phase (G n) (hpos n) w))

/-- The actual approximants, not merely an abstract continuous map, realize
each inner free profile and its image simultaneously. -/
theorem Parameters.phaseMap_has_approximants (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) :
    ∃ G : ℕ → FiniteGraph 3,
      (∀ n, 0 < (G n).1) ∧
      (∀ n, (decodeGraph (forbiddenCompiler β)).HomFree (G n).2) ∧
      Tendsto (fun n => (G n).1) atTop atTop ∧
      Tendsto (fun n => SetFamily.profile (G n)) atTop (𝓝 W) ∧
      Tendsto (fun n => p.readbackApproxProfile β A phase (G n).1 (G n).2 w
        (fun _ => ((G n).1 : ℝ)⁻¹)) atTop (𝓝 (p.phaseMap β A phase w W)) := by
  obtain ⟨G,hpos,hfree,hsize,hlim⟩ := SetFamily.exists_positive_homFree_sequence (innerFamily β) W hW
  refine ⟨G,hpos,?_,hsize,hlim,p.approx_profile_tendsto β A phase w hw G hpos hsize W hlim⟩
  intro n
  exact (GraphCodeSingleton.homFree_iff (forbiddenCompiler β) (G n).2).mp (hfree n)

end TuranUniversality.StructuralThree.ClockedFixedParameters
