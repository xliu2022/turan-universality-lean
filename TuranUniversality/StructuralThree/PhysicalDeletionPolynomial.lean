module

public import TuranUniversality.StructuralThree.PhysicalHomogeneity
public import TuranUniversality.StructuralThree.DeclaredInnerSupport
public import TuranUniversality.StructuralThree.AmbiguityDeletionPath

@[expose] public section

/-! # The deletion polynomial of the actual completed ambiguous graph

The coefficients retain the physical defect and the ambiguous atomic
diagonal. All inner edges lie on the declared side. The exact graph identity
holds at every real path parameter; nonnegative weights and a Lagrangian
bound are used only for the coefficient bounds.
-/

namespace TuranUniversality.StructuralThree.PhysicalDeletionPolynomial

open scoped BigOperators
open Weighted AmbiguityHomogeneity PhysicalHomogeneity

universe u v w t c a

variable {Roots : Type u} {Declared : Type t} {Amb : Type a}

noncomputable def pathWeights (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (ρ : ℝ) : Roots ⊕ (Declared ⊕ Amb) → ℝ :=
  Sum.elim (fun r => (1 - ρ) * z r)
    (Sum.elim (fun d => (1 - ρ) * x d) (fun i => ρ * b i))

theorem pathWeights_probability [Fintype Roots] [Fintype Declared] [Fintype Amb]
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hmass : rootMass z + (∑ d, x d) = 1) (hsum : (∑ i, b i) = 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ProbabilityWeights (pathWeights z x b ρ) := by
  constructor
  · intro v
    cases v with
    | inl r => exact mul_nonneg (sub_nonneg.mpr hρ.2) (hz r)
    | inr d =>
      cases d with
      | inl d => exact mul_nonneg (sub_nonneg.mpr hρ.2) (hx d)
      | inr i => exact mul_nonneg hρ.1 (hb i)
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ r, (1 - ρ) * z r) + ((∑ d, (1 - ρ) * x d) + ∑ i, ρ * b i) = 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    change (1 - ρ) * rootMass z + ((1 - ρ) * (∑ d, x d) + ρ * 1) = 1
    linear_combination (1 - ρ) * hmass

variable {Kinds : Type v} {Modules : Type w} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb]
  {S : ScalarData Roots Kinds Modules}

/-- The actual declared-side score, including physical loss and inner reward. -/
noncomputable def coefficientA (P : SaturatedPresentation S Declared Components)
    (J : RGraph (Declared ⊕ Amb) 3) (z : Roots → ℝ) (x : Declared → ℝ) : ℝ :=
  S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x +
    J.edgePolynomial (Sum.elim x (fun _ => 0))

/-- The actual common-code contribution and the declared--ambiguous cross term. -/
noncomputable def coefficientB (S : ScalarData Roots Kinds Modules) (I : Amb → Finset Kinds)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) : ℝ :=
  (∑ i, commonCodeCoefficient S.codes z (I i) * b i) + rootMass z * (∑ d, x d)

/-- The actual ambiguous pair contribution, retaining its atomic diagonal. -/
noncomputable def coefficientC (z : Roots → ℝ) (b : Amb → ℝ) : ℝ :=
  rootMass z * (1 - ∑ i, (b i) ^ 2)

/-- The edge polynomial of the specified actual completed graph on the path. -/
noncomputable def score (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) : ℝ :=
  (AmbiguousModel.model P I J).toRGraph.edgePolynomial (pathWeights z x b ρ)

/-- Every coefficient is obtained from the actual finite graph and relations.
The identity does not require signs or a restriction on the real parameter. -/
theorem score_eq_cubic (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : DeclaredInnerSupport.Supported J) (hsum : (∑ i, b i) = 1) :
    score P I J z x b ρ =
      AmbiguityDeletion.cubic (coefficientA P J z x) (coefficientB S I z x b)
        (coefficientC z b) 0 ρ := by
  have hcommon : (∑ i, commonCodeCoefficient S.codes (fun r => (1 - ρ) * z r) (I i) *
      (ρ * b i)) = (1 - ρ) ^ 2 * ρ * ∑ i, commonCodeCoefficient S.codes z (I i) * b i := by
    simp_rw [commonCodeCoefficient_scale]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hb : (∑ i, ρ * b i) = ρ := by rw [← Finset.mul_sum, hsum, mul_one]
  have hb₂ : (∑ i, (ρ * b i) ^ 2) = ρ ^ 2 * ∑ i, (b i) ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  unfold score pathWeights
  rw [AmbiguousModel.edgePolynomial, typePartition_mass_scale, phi_scale,
    weightedDefect_scale, rootMass_scale,
    DeclaredInnerSupport.edgePolynomial_scale J hJ x (fun i => ρ * b i) (1 - ρ),
    hcommon, hb, hb₂, ← Finset.mul_sum]
  unfold coefficientA coefficientB coefficientC AmbiguityDeletion.cubic
  ring

theorem coefficientA_le (P : SaturatedPresentation S Declared Components)
    (J : RGraph (Declared ⊕ Amb) 3) (z : Roots → ℝ) (x : Declared → ℝ) (u : ℝ)
    (hJ : DeclaredInnerSupport.Supported J) (hz : ∀ r, 0 ≤ z r)
    (hx : ∀ d, 0 ≤ x d) (hlag : J.lagrangian ≤ 6 * u) :
    coefficientA P J z x ≤ S.phi z ((typePartition P.kind).mass x) + u * (∑ d, x d) ^ 3 := by
  have hinner := DeclaredInnerSupport.edgePolynomial_le_reward J hJ x (fun _ => 0) u hx hlag
  have hdefect := P.weightedDefect_nonneg z x hz
  unfold coefficientA
  linarith

omit [Fintype Modules] [DecidableEq Modules] [DecidableEq Declared] [DecidableEq Amb] in
theorem coefficientB_le (S : ScalarData Roots Kinds Modules) (I : Amb → Finset Kinds)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hb : ∀ i, 0 ≤ b i) (hsum : (∑ i, b i) = 1)
    (hI : ∀ i, 2 ≤ (I i).card) :
    coefficientB S I z x b ≤ ambiguityCap z + rootMass z * (∑ d, x d) := by
  by_cases hq : 0 < Fintype.card Roots
  · have hcommon : (∑ i, commonCodeCoefficient S.codes z (I i) * b i) ≤ ambiguityCap z := by
      calc
        _ ≤ ∑ i, ambiguityCap z * b i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (commonCodeCoefficient_le_cap S.codes z (I i) hq hz (hI i))
            (hb i)
        _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
    unfold coefficientB
    linarith
  · have hu : (Finset.univ : Finset Roots) = ∅ := by
      apply Finset.card_eq_zero.mp
      simpa only [Finset.card_univ] using Nat.eq_zero_of_not_pos hq
    have hpairs : (∅ : Finset Roots).powersetCard 2 = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [coefficientB, commonCodeCoefficient, commonCodePairs, ambiguityCap, rootMass,
      rootVariance, hu, hpairs]

omit [DecidableEq Roots] [DecidableEq Amb] in
theorem coefficientC_le (z : Roots → ℝ) (b : Amb → ℝ) (hz : ∀ r, 0 ≤ z r) :
    coefficientC z b ≤ rootMass z := by
  have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  have hb : 0 ≤ ∑ i, (b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (b i)
  unfold coefficientC
  nlinarith [mul_nonneg hs hb]

theorem hasDerivAt_score (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : DeclaredInnerSupport.Supported J) (hsum : (∑ i, b i) = 1) :
    HasDerivAt (score P I J z x b)
      (AmbiguityDeletion.cubicSlope (coefficientA P J z x) (coefficientB S I z x b)
        (coefficientC z b) 0 ρ) ρ := by
  have heq : score P I J z x b =
      AmbiguityDeletion.cubic (coefficientA P J z x) (coefficientB S I z x b)
        (coefficientC z b) 0 := by
    funext t
    exact score_eq_cubic P I J z x b t hJ hsum
  rw [heq]
  exact AmbiguityDeletion.hasDerivAt_cubic _ _ _ _ _

end TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
