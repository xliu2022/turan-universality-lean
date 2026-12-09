module

public import TuranUniversality.StructuralThree.SubgraphDeletionPath
public import TuranUniversality.StructuralThree.GeneralAmbiguityDeficit

@[expose] public section

/-! # Ambiguity deletion for an actual subgraph

A subgraph has a smaller ambiguous marginal than the completed model. Its
own high score therefore gives a strictly negative path derivative. The
barrier applies to that same actual score, preserving every missing edge in
both endpoints. The resulting global deficit includes the boundary where
all mass is ambiguous.
-/

namespace TuranUniversality.StructuralThree.PhysicalDeletionPolynomial

open scoped BigOperators
open Weighted AmbiguityHomogeneity AmbiguityDeletion

universe u v w t c a

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb] {S : ScalarData Roots Kinds Modules}

/-- The actual subgraph score is bounded by the already proved scalar envelope. -/
theorem subgraphScore_le_cappedScore (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u ε ρ : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hsum : (∑ i, b i) = 1) (hI : ∀ i, 2 ≤ (I i).card)
    (hlag : J.lagrangian ≤ 6 * u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    subgraphScore G z x b ρ ≤ S.cappedScore (fun r => (1 - ρ) * z r)
      (fun A => (1 - ρ) * (typePartition P.kind).mass x A) ρ 0 ε := by
  apply (subgraphScore_mono G (AmbiguousModel.model P I J).toRGraph hsub
    z x b ρ hz hx hb hρ0 hρ1).trans
  rw [subgraphScore_completion, score_eq_cubic P I J z x b ρ hJ hsum]
  exact S.controlled_cubic_le_cappedScore z ((typePartition P.kind).mass x)
    (coefficientA P J z x) (coefficientB S I z x b) (coefficientC z b) 0 u ε ρ
    (mass_nonneg P.kind x hx) hρ0 hρ1 hu0 hu
    (by simpa only [typeMass_mass] using coefficientA_le P J z x u hJ hz hx hlag)
    (by simpa only [typeMass_mass] using coefficientB_le S I z x b hz hb hsum hI)
    (coefficientC_le z b hz) hu0

/-- The marginal bound is derived from actual edge inclusion, not a bound
on a different graph's initial score. -/
theorem subgraphMarginal_le (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u ρ : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hsum : (∑ i, b i) = 1) (hI : ∀ i, 2 ≤ (I i).card)
    (hu0 : 0 ≤ u) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    subgraphMarginal G z x b ρ ≤ ambiguityCap (fun r => (1 - ρ) * z r) +
      rootMass (fun r => (1 - ρ) * z r) *
        (typeMass (fun A => (1 - ρ) * (typePartition P.kind).mass x A) + ρ) + 3 * u * ρ ^ 2 := by
  apply (subgraphMarginal_mono G (AmbiguousModel.model P I J).toRGraph hsub
    z x b ρ hz hx hb hρ0 hρ1).trans
  rw [subgraphMarginal_completion P I J z x b ρ hJ hsum]
  exact S.controlled_cubic_marginal_le z ((typePartition P.kind).mass x)
    (coefficientB S I z x b) (coefficientC z b) 0 u ρ hρ0 hρ1
    (by simpa only [typeMass_mass] using coefficientB_le S I z x b hz hb hsum hI)
    (coefficientC_le z b hz) hu0

variable [Nonempty (Roots ⊕ Kinds)]

/-- Every high-score point of the actual subgraph has the strict deletion slope. -/
theorem subgraph_slope_le (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u ρ : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hI : ∀ i, 2 ≤ (I i).card) (hlag : J.lagrangian ≤ 6 * u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ subgraphScore G z x b ρ) :
    subgraphSlope G z x b ρ ≤ -S.ambiguityGap / (1 - ρ) := by
  have hc : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  have hzρ : ∀ r, 0 ≤ (1 - ρ) * z r := fun r => mul_nonneg hc (hz r)
  have hyρ : ∀ A, 0 ≤ (1 - ρ) * (typePartition P.kind).mass x A :=
    fun A => mul_nonneg hc (mass_nonneg P.kind x hx A)
  have hmassρ : rootMass (fun r => (1 - ρ) * z r) +
      (typeMass (fun A => (1 - ρ) * (typePartition P.kind).mass x A) + ρ) = 1 := by
    rw [rootMass_scale, typeMass_scale, typeMass_mass]
    linear_combination (1 - ρ) * hmass
  have hcap := subgraphScore_le_cappedScore P I J G z x b u ε ρ hsub hJ hz hx hb
    hsum hI hlag hu0 hu hρ0 hρ1.le
  have hmargin := S.ambiguity_direction_margin ε L h (fun r => (1 - ρ) * z r)
    (fun A => (1 - ρ) * (typePartition P.kind).mass x A) ρ 0 (subgraphScore G z x b ρ)
    hzρ hyρ hρ0 (by norm_num) hmassρ hcap hnear
  have hM := (subgraphMarginal_le P I J G z x b u ρ hsub hJ hz hx hb hsum hI
    hu0 hρ0 hρ1.le).trans
    (S.ambiguous_marginal_le (fun r => (1 - ρ) * z r)
      (fun A => (1 - ρ) * (typePartition P.kind).mass x A) ρ u
      h.roots_pos hρ0 (by linarith [h.epsilon_pos]) hmassρ hmargin.1.le)
  have hgap := hmargin.2.2
  change S.ambiguityGap ≤ _ at hgap
  apply (le_div_iff₀ (sub_pos.mpr hρ1)).mpr
  rw [mul_comm, subgraph_euler]
  linarith

/-- A high actual score excludes the all-ambiguous endpoint. -/
theorem subgraph_lt_one_of_high_score (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u w : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hI : ∀ i, 2 ≤ (I i).card) (hlag : J.lagrangian ≤ 6 * u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ subgraphScore G z x b w) :
    w < 1 := by
  have hc : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hzρ : ∀ r, 0 ≤ (1 - w) * z r := fun r => mul_nonneg hc (hz r)
  have hyρ : ∀ A, 0 ≤ (1 - w) * (typePartition P.kind).mass x A :=
    fun A => mul_nonneg hc (mass_nonneg P.kind x hx A)
  have hmassw : rootMass (fun r => (1 - w) * z r) +
      (typeMass (fun A => (1 - w) * (typePartition P.kind).mass x A) + w) = 1 := by
    rw [rootMass_scale, typeMass_scale, typeMass_mass]
    linear_combination (1 - w) * hmass
  have hcap := subgraphScore_le_cappedScore P I J G z x b u ε w hsub hJ hz hx hb
    hsum hI hlag hu0 hu hw0 hw1
  have hmargin := S.ambiguity_direction_margin ε L h (fun r => (1 - w) * z r)
    (fun A => (1 - w) * (typePartition P.kind).mass x A) w 0 (subgraphScore G z x b w)
    hzρ hyρ hw0 (by norm_num) hmassw hcap hnear
  have hq : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  have hv : 0 < typeMass (fun A => (1 - w) * (typePartition P.kind).mass x A) :=
    (by positivity : (0 : ℝ) < 3 / ((Fintype.card Roots : ℝ) + 3)).trans hmargin.1
  have hs : 0 ≤ rootMass (fun r => (1 - w) * z r) :=
    Finset.sum_nonneg fun r _ => hzρ r
  linarith

/-- The actual subgraph retains a high score throughout deletion, with a
logarithmic gain measured using that same graph at both endpoints. -/
theorem subgraph_ambiguity_deletion (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u w : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hI : ∀ i, 2 ≤ (I i).card) (hlag : J.lagrangian ≤ 6 * u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ subgraphScore G z x b w) :
    (∀ ρ ∈ Set.Icc 0 w, subgraphScore G z x b w ≤ subgraphScore G z x b ρ) ∧
      -S.ambiguityGap * Real.log (1 - w) ≤ subgraphScore G z x b 0 - subgraphScore G z x b w ∧
      S.ambiguityGap * w ≤ -S.ambiguityGap * Real.log (1 - w) := by
  exact DeletionBarrier.deletion_barrier_of_hasDerivAt
    (subgraphScore G z x b) (subgraphSlope G z x b)
    (S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3) S.ambiguityGap w
    hw0 hw1 (S.ambiguityGap_pos ε L h)
    (fun ρ _ => hasDerivAt_subgraphScore G z x b ρ)
    (fun ρ hρ hp => subgraph_slope_le P I J G ε L h z x b u ρ
      hsub hJ hz hx hb hmass hsum hI hlag hu0 hu hρ.1 (hρ.2.trans_lt hw1) hp) hnear

/-- A bound on the actual fully deleted graph gives a global linear deficit
for that graph, including zero retained mass. -/
theorem subgraph_ambiguity_deficit (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u w F : ℝ)
    (hsub : G.edges ⊆ (AmbiguousModel.model P I J).toRGraph.edges)
    (hJ : DeclaredInnerSupport.Supported J)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hI : ∀ i, 2 ≤ (I i).card) (hlag : J.lagrangian ≤ 6 * u)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hF : S.macroMaximum ≤ F) (hzero : subgraphScore G z x b 0 ≤ F) :
    S.ambiguityPenalty * w ≤ F - subgraphScore G z x b w := by
  by_cases hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ subgraphScore G z x b w
  · have hwlt := subgraph_lt_one_of_high_score P I J G ε L h z x b u w
      hsub hJ hz hx hb hmass hsum hI hlag hu0 hu hw0 hw1 hnear
    have hdel := subgraph_ambiguity_deletion P I J G ε L h z x b u w
      hsub hJ hz hx hb hmass hsum hI hlag hu0 hu hw0 hwlt hnear
    have hpen : S.ambiguityPenalty * w ≤ S.ambiguityGap * w :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hw0
    exact hpen.trans ((hdel.2.2.trans hdel.2.1).trans (sub_le_sub_right hzero _))
  · have hpen : S.ambiguityPenalty * w ≤ S.ambiguityPenalty := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw1 (S.ambiguityPenalty_pos ε L h).le
    have hmin : S.ambiguityPenalty ≤ 1 / (Fintype.card Roots : ℝ) ^ 3 := min_le_right _ _
    linarith

end TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
