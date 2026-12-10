module

public import TuranUniversality.StructuralThree.RoleTemplateCoupling
public import TuranUniversality.StructuralThree.RoleSubstitutionLimits
public import TuranUniversality.Density.WeightedHomConvergence

@[expose] public section

/-! # Full profiles of original role templates

Auxiliary labels may be made arbitrarily diffuse without changing the
original inner profile.  Consequently the error is controlled solely by
the original vertices in repeatable outer roles.  This gives full-profile
convergence under actual same-carrier template editing, including tests
with isolated vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.RoleTemplateProfiles

open Density Filter RoleTemplateGraph RoleTemplateWeights RoleTemplateCoupling WeightedRestrictedCollisions
open scoped BigOperators Classical Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def uniformWeights (n : ℕ) (_ : Fin (n+1)) : ℝ := ((n+1 : ℕ) : ℝ)⁻¹

theorem uniform_probability (n : ℕ) : ProbabilityWeights (uniformWeights n) := by
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
  simp only [uniformWeights,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_inv_cancel₀ hn

theorem uniform_square_sum (n : ℕ) : (∑ k, (uniformWeights n k)^2) = 1 / ((n+1 : ℕ) : ℝ) := by
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [uniformWeights,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

universe u v w t
variable {Roles : Type u} {U : Type v} {V : Type w}
  [Fintype Roles] [DecidableEq Roles] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V]

def inflatedWeights (a : V → ℝ) (n : ℕ) (p : V × Fin (n+1)) : ℝ :=
  a p.1 * uniformWeights n p.2

omit [DecidableEq V] in
theorem inflated_probability (a : V → ℝ) (ha : ProbabilityWeights a) (n : ℕ) :
    ProbabilityWeights (inflatedWeights a n) :=
  probabilityWeights_product a (uniformWeights n) ha (uniform_probability n)

theorem pushforward_inflated (a : V → ℝ) (n : ℕ) :
    pushforwardWeight Prod.fst (inflatedWeights a n) = a := by
  funext v
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type]
  simp [inflatedWeights,← Finset.mul_sum,(uniform_probability n).2]

omit [DecidableEq V] in
theorem inflated_square_sum (a : V → ℝ) (n : ℕ) :
    (∑ p, (inflatedWeights a n p)^2) = (∑ v, (a v)^2) / ((n+1 : ℕ) : ℝ) := by
  simp only [inflatedWeights,Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,uniform_square_sum]
  rw [← Finset.sum_mul]
  ring

theorem inflated_inner_coordinate (H : RGraph U 3) (J : RGraph V 3) (a : V → ℝ) (n : ℕ) :
    H.weightedHomDensity (J.inverseImage (Prod.fst : V × Fin (n+1) → V)) (inflatedWeights a n) =
      H.weightedHomDensity J a := by
  rw [RGraph.weightedHomDensity_inverseImage,pushforward_inflated]

private theorem le_of_auxiliary_labels (a b c : ℝ)
    (h : ∀ n : ℕ, a ≤ b + c / ((n+1 : ℕ) : ℝ)) : a ≤ b := by
  have ht : Tendsto (fun n : ℕ => c / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat c)
  have hs : Tendsto (fun n : ℕ => b + c / ((n+1 : ℕ) : ℝ)) atTop (𝓝 b) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hs (Eventually.of_forall h)

/-- The finite error depends only on the original repeatable-role atoms.
There is no small-atom hypothesis on the original inner graph. -/
theorem coordinate_error (P : FiniteRolePattern Roles 3) (o : Roles)
    (D : Finset Roles) (hD : RepeatOnly P D) (ρ : V → Roles) (J : RGraph V 3)
    (H : RGraph U 3) (x a : V → ℝ) (hx : ProbabilityWeights x) (ha : ProbabilityWeights a)
    (hpayload : ∀ v, (if ρ v = o then x v else 0) = pushforwardWeight ρ x o * a v) :
    |H.weightedHomDensity (graph P o ρ J) x - RoleSubstitution.coordinate P o H
      (pushforwardWeight ρ x) (fun K => K.weightedHomDensity J a)| ≤
      (Fintype.card U : ℝ)^2 * squareMass (collisionSet ρ D) x := by
  apply le_of_auxiliary_labels _ _ ((Fintype.card U : ℝ)^2 * (1 + ∑ v, (a v)^2))
  intro n
  let T := RoleSubstitution.graph P o (J.inverseImage (Prod.fst : V × Fin (n+1) → V))
  let y : Roles × (V × Fin (n+1)) → ℝ := fun p =>
    pushforwardWeight ρ x p.1 * (a p.2.1 * uniformWeights n p.2.2)
  have h₁ := coordinate_coupling_error P o D hD ρ J H x a (uniformWeights n)
    hx ha (uniform_probability n) hpayload
  change |H.weightedHomDensity (graph P o ρ J) x - H.weightedHomDensity T y| ≤ _ at h₁
  have h₂ := RoleSubstitution.coordinate_error P o H
    (J.inverseImage (Prod.fst : V × Fin (n+1) → V)) (pushforwardWeight ρ x) (inflatedWeights a n)
    (pushforwardWeight_probability ρ x hx) (inflated_probability a ha n)
  have he : (fun K : RGraph U 3 => K.weightedHomDensity
      (J.inverseImage (Prod.fst : V × Fin (n+1) → V)) (inflatedWeights a n)) =
      fun K => K.weightedHomDensity J a := by
    funext K
    exact inflated_inner_coordinate K J a n
  rw [he] at h₂
  change |H.weightedHomDensity T y - RoleSubstitution.coordinate P o H
    (pushforwardWeight ρ x) (fun K => K.weightedHomDensity J a)| ≤ _ at h₂
  have h := (abs_sub_le (H.weightedHomDensity (graph P o ρ J) x)
    (H.weightedHomDensity T y) (RoleSubstitution.coordinate P o H
      (pushforwardWeight ρ x) (fun K => K.weightedHomDensity J a))).trans (add_le_add h₁ h₂)
  rw [uniform_square_sum,inflated_square_sum] at h
  convert h using 1
  ring

theorem coordinate_error_normalized (P : FiniteRolePattern Roles 3) (o : Roles)
    (D : Finset Roles) (hD : RepeatOnly P D) (ρ : V → Roles) (J : RGraph V 3)
    (H : RGraph U 3) (x : V → ℝ) (hx : ProbabilityWeights x)
    (hm : 0 < pushforwardWeight ρ x o) :
    |H.weightedHomDensity (graph P o ρ J) x - RoleSubstitution.coordinate P o H
      (pushforwardWeight ρ x) (fun K => K.weightedHomDensity J (RoleTemplateWeights.innerWeights ρ o x))| ≤
      (Fintype.card U : ℝ)^2 * squareMass (collisionSet ρ D) x :=
  coordinate_error P o D hD ρ J H x (RoleTemplateWeights.innerWeights ρ o x) hx
    (RoleTemplateWeights.innerWeights_probability ρ o x hx.1 hm) (payload_factor ρ o x (ne_of_gt hm))

variable {Index : Type t} {Host : Index → Type w}
  [∀ i, Fintype (Host i)] [∀ i, DecidableEq (Host i)]
  (P : FiniteRolePattern Roles 3) (o : Roles) (D : Finset Roles) (hD : RepeatOnly P D)
  (ρ : ∀ i, Host i → Roles) (J : ∀ i, RGraph (Host i) 3)
  (x : ∀ i, Host i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))

include hD hx in
theorem profile_tendsto (l : Filter Index) (z : Roles → ℝ) (W : SetFamily.Profile 3)
    (hmass : ∀ᶠ i in l, 0 < pushforwardWeight (ρ i) (x i) o)
    (hm : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) l (𝓝 z))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i) (RoleTemplateWeights.innerWeights (ρ i) o (x i))) l (𝓝 W))
    (hsmall : Tendsto (fun i => squareMass (collisionSet (ρ i) D) (x i)) l (𝓝 0)) :
    Tendsto (fun i => SetFamily.weightedProfile (graph P o (ρ i) (J i)) (x i)) l
      (𝓝 (RoleSubstitution.phaseMap P o z W)) := by
  have hphase := ((RoleSubstitution.continuous_phaseMap P o).tendsto (z,W)).comp
    (hm.prodMk_nhds hW)
  apply tendsto_pi_nhds.mpr
  intro H
  have herr : Tendsto (fun i => H.2.weightedHomDensity (graph P o (ρ i) (J i)) (x i) -
      RoleSubstitution.phaseMap P o (pushforwardWeight (ρ i) (x i))
        (SetFamily.weightedProfile (J i) (RoleTemplateWeights.innerWeights (ρ i) o (x i))) H) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun i => abs_nonneg _))
      (hmass.mono fun i hi => ?_) (by simpa using hsmall.const_mul ((H.1:ℝ)^2))
    simpa only [RoleSubstitution.phaseMap,SetFamily.weightedProfile,Fintype.card_fin] using
      coordinate_error_normalized P o D hD (ρ i) (J i) H.2 (x i) (hx i) hi
  have hc := (tendsto_pi_nhds.mp hphase) H
  simpa only [Function.comp_apply,SetFamily.weightedProfile,sub_add_cancel,zero_add] using herr.add hc

include hD hx in
/-- A genuine edit approximation on the original carrier transfers every
ordinary homomorphism coordinate to the whole-inner phase map. -/
theorem original_profile_tendsto (G : ∀ i, RGraph (Host i) 3)
    (l : Filter Index) (z : Roles → ℝ) (W : SetFamily.Profile 3)
    (hmass : ∀ᶠ i in l, 0 < pushforwardWeight (ρ i) (x i) o)
    (hm : Tendsto (fun i => pushforwardWeight (ρ i) (x i)) l (𝓝 z))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i) (RoleTemplateWeights.innerWeights (ρ i) o (x i))) l (𝓝 W))
    (hsmall : Tendsto (fun i => squareMass (collisionSet (ρ i) D) (x i)) l (𝓝 0))
    (hedit : Tendsto (fun i => ((G i).edgeSymmDifference (graph P o (ρ i) (J i))).edgePolynomial
      (x i)) l (𝓝 0)) :
    Tendsto (fun i => SetFamily.weightedProfile (G i) (x i)) l
      (𝓝 (RoleSubstitution.phaseMap P o z W)) := by
  have ht := profile_tendsto P o D hD ρ J x hx l z W hmass hm hW hsmall
  apply tendsto_pi_nhds.mpr
  intro H
  have hd := H.2.weightedHomDensity_sub_tendsto_zero_of_mismatch G
    (fun i => graph P o (ρ i) (J i)) x hx l hedit
  have hc := (tendsto_pi_nhds.mp ht) H
  simpa only [SetFamily.weightedProfile,sub_add_cancel,zero_add] using hd.add hc

end TuranUniversality.StructuralThree.RoleTemplateProfiles
