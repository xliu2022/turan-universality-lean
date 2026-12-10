module

public import TuranUniversality.StructuralThree.RoleSubstitutionProfiles
public import TuranUniversality.Structural.ExtremalProfileSequences

@[expose] public section

/-! # Ordinary profile limits of genuine finite role substitutions -/

namespace TuranUniversality.StructuralThree.RoleSubstitution

open Density Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

universe u v w
variable {Roles : Type u} [Fintype Roles] [DecidableEq Roles]

theorem profile_tendsto (P : FiniteRolePattern Roles 3) (o : Roles)
    {I : Type v} {V : I → Type w} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (J : ∀ i, RGraph (V i) 3) (z : I → Roles → ℝ) (a : ∀ i, V i → ℝ)
    (hz : ∀ i, ProbabilityWeights (z i)) (ha : ∀ i, ProbabilityWeights (a i))
    (l : Filter I) (z₀ : Roles → ℝ) (W : SetFamily.Profile 3)
    (hzlim : Tendsto z l (𝓝 z₀))
    (hW : Tendsto (fun i => SetFamily.weightedProfile (J i) (a i)) l (𝓝 W))
    (hsmall : Tendsto (fun i => ∑ v, (a i v)^2) l (𝓝 0)) :
    Tendsto (fun i => SetFamily.weightedProfile (graph P o (J i))
      (fun v => z i v.1*a i v.2)) l (𝓝 (phaseMap P o z₀ W)) := by
  have hphase := ((continuous_phaseMap P o).tendsto (z₀,W)).comp (hzlim.prodMk_nhds hW)
  apply tendsto_pi_nhds.mpr
  intro H
  have herr : Tendsto (fun i => H.2.weightedHomDensity (graph P o (J i))
      (fun v => z i v.1*a i v.2) -
      phaseMap P o (z i) (SetFamily.weightedProfile (J i) (a i)) H) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) _
      (by simpa using hsmall.const_mul ((H.1:ℝ)^2))
    intro i
    simpa only [Fintype.card_fin,phaseMap,SetFamily.weightedProfile] using
      coordinate_error P o H.2 (J i) (z i) (a i) (hz i) (ha i)
  have hc := (tendsto_pi_nhds.mp hphase) H
  simpa only [Function.comp_apply,SetFamily.weightedProfile,sub_add_cancel,zero_add] using herr.add hc

end TuranUniversality.StructuralThree.RoleSubstitution
