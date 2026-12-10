module

public import TuranUniversality.StructuralThree.RoleSubstitutionLimits

@[expose] public section

/-! # Entire ordinary inner limit spaces are realized by finite substitutions -/

namespace TuranUniversality.StructuralThree.RoleSubstitution

open Density Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

universe u
variable {Roles : Type u} [Fintype Roles] [DecidableEq Roles]

/-- Legality of actual finite substitutions transfers all ordinary free
inner profiles, without choosing a restricted set of inner limits. -/
theorem phaseMap_free_of_models (P : FiniteRolePattern Roles 3) (o : Roles)
    (F Q : Finset (FiniteGraph 3)) (z : Roles → ℝ) (hz : ProbabilityWeights z)
    (hmodel : ∀ J : FiniteGraph 3, 0 < J.1 → familyHomFree Q J.2 →
      familyHomFree F (graph P o J.2))
    (W : SetFamily.Profile 3) (hW : W ∈ SetFamily.freeLimitProfiles (Q : Set _)) :
    phaseMap P o z W ∈ SetFamily.freeLimitProfiles (F : Set _) := by
  obtain ⟨G,hpos,hfree,hsize,hlim⟩ := SetFamily.exists_positive_homFree_sequence Q W hW
  let a : (n : ℕ) → Fin (G n).1 → ℝ := fun n _ => ((G n).1 : ℝ)⁻¹
  have ha (n : ℕ) : ProbabilityWeights (a n) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
    simp [a,ne_of_gt (hpos n)]
  have hsmall : Tendsto (fun n => ∑ v, (a n v)^2) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∑ v, (a n v)^2) = ((G n).1 : ℝ)⁻¹ := by
      have hn : ((G n).1:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (hpos n)
      simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    simp_rw [heq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  have hweighted : Tendsto (fun n => SetFamily.weightedProfile (G n).2 (a n)) atTop (𝓝 W) := by
    simpa only [a,SetFamily.weightedProfile_uniform] using hlim
  have ht := profile_tendsto P o (fun n => (G n).2) (fun _ => z) a
    (fun _ => hz) ha atTop z W tendsto_const_nhds hweighted hsmall
  apply (SetFamily.isCompact_freeLimitProfiles (F : Set _)).isClosed.mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  refine ⟨SetFamily.isLimitProfile_weighted (graph P o (G n).2) _
    (probabilityWeights_product z (a n) hz (ha n)),?_⟩
  intro H hH
  exact H.2.weightedHomDensity_eq_zero_of_homFree _ (hmodel (G n) (hpos n) (hfree n) H hH) _

end TuranUniversality.StructuralThree.RoleSubstitution
