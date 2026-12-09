module

public import TuranUniversality.StructuralThree.SubgraphDeletionPath
public import TuranUniversality.StructuralThree.AmbiguousInnerSupport

@[expose] public section

/-! # The actual deletion polynomial with an ambiguous inner payload

The inner graph is supported on ambiguous vertices. Its contribution is the
actual coefficient of the removed-mass cube, while the retained coefficient
keeps the physical relation defect. All polynomial identities allow signed
weights and arbitrary real path parameters.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted AmbiguityHomogeneity PhysicalHomogeneity

universe u v w t c a

namespace AmbiguousInnerSupport

variable {Declared : Type t} {Amb : Type a}
  [DecidableEq Declared] [DecidableEq Amb] [Fintype Amb]

/-- Only ambiguous coordinates occur in the actual inner edge products. -/
theorem edgePolynomial_scale {r : ℕ} (J : RGraph (Declared ⊕ Amb) r)
    (hJ : ∀ e ∈ J.edges, e ⊆ support Declared Amb)
    (x : Declared → ℝ) (b : Amb → ℝ) (c : ℝ) :
    J.edgePolynomial (Sum.elim x (fun i => c * b i)) =
      c ^ r * J.edgePolynomial (Sum.elim (fun _ => 0) b) := by
  unfold RGraph.edgePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  calc
    (∏ v ∈ e, Sum.elim x (fun i => c * b i) v) =
        ∏ v ∈ e, c * Sum.elim (fun _ : Declared => 0) b v := by
      apply Finset.prod_congr rfl
      intro v hv
      obtain ⟨i, rfl⟩ := (mem_support_iff v).mp (hJ e he hv)
      rfl
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, J.uniform e he]

end AmbiguousInnerSupport

namespace PhysicalDeletionPolynomial

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb] {S : ScalarData Roots Kinds Modules}

/-- The retained score contains no ambiguous inner edge. -/
noncomputable def ambiguousCoefficientA (P : SaturatedPresentation S Declared Components)
    (z : Roots → ℝ) (x : Declared → ℝ) : ℝ :=
  S.phi z ((typePartition P.kind).mass x) - P.weightedDefect z x

/-- The actual inner contribution at unit ambiguous mass. -/
noncomputable def ambiguousCoefficientU (J : RGraph (Declared ⊕ Amb) 3)
    (b : Amb → ℝ) : ℝ := J.edgePolynomial (Sum.elim (fun _ => 0) b)

theorem score_eq_cubic_of_ambiguous (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hsum : (∑ i, b i) = 1) :
    score P I J z x b ρ =
      AmbiguityDeletion.cubic (ambiguousCoefficientA P z x) (coefficientB S I z x b)
        (coefficientC z b) (ambiguousCoefficientU J b) ρ := by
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
    AmbiguousInnerSupport.edgePolynomial_scale J hJ (fun d => (1 - ρ) * x d) b ρ,
    hcommon, hb, hb₂, ← Finset.mul_sum]
  unfold ambiguousCoefficientA coefficientB coefficientC ambiguousCoefficientU AmbiguityDeletion.cubic
  ring

theorem ambiguousCoefficientA_le (P : SaturatedPresentation S Declared Components)
    (z : Roots → ℝ) (x : Declared → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hu : 0 ≤ u) :
    ambiguousCoefficientA P z x ≤
      S.phi z ((typePartition P.kind).mass x) + u * (∑ d, x d) ^ 3 := by
  have hdefect := P.weightedDefect_nonneg z x hz
  have hreward : 0 ≤ u * (∑ d, x d) ^ 3 :=
    mul_nonneg hu (pow_nonneg (Finset.sum_nonneg fun d _ => hx d) 3)
  unfold ambiguousCoefficientA
  linarith

theorem ambiguousCoefficientU_le (J : RGraph (Declared ⊕ Amb) 3)
    (b : Amb → ℝ) (u : ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hb : ∀ i, 0 ≤ b i) (hsum : (∑ i, b i) = 1) (hlag : J.lagrangian ≤ 6 * u) :
    ambiguousCoefficientU J b ≤ u := by
  simpa only [ambiguousCoefficientU, hsum, one_pow, mul_one] using
    AmbiguousInnerSupport.edgePolynomial_le J hJ (fun _ => 0) b u hb hlag

theorem hasDerivAt_score_of_ambiguous (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hsum : (∑ i, b i) = 1) :
    HasDerivAt (score P I J z x b)
      (AmbiguityDeletion.cubicSlope (ambiguousCoefficientA P z x) (coefficientB S I z x b)
        (coefficientC z b) (ambiguousCoefficientU J b) ρ) ρ := by
  have heq : score P I J z x b =
      AmbiguityDeletion.cubic (ambiguousCoefficientA P z x) (coefficientB S I z x b)
        (coefficientC z b) (ambiguousCoefficientU J b) := by
    funext t
    exact score_eq_cubic_of_ambiguous P I J z x b t hJ hsum
  rw [heq]
  exact AmbiguityDeletion.hasDerivAt_cubic _ _ _ _ _

theorem subgraphSlope_completion_of_ambiguous (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hsum : (∑ i, b i) = 1) :
    subgraphSlope (AmbiguousModel.model P I J).toRGraph z x b ρ =
      AmbiguityDeletion.cubicSlope (ambiguousCoefficientA P z x) (coefficientB S I z x b)
        (coefficientC z b) (ambiguousCoefficientU J b) ρ :=
  (hasDerivAt_subgraphScore (AmbiguousModel.model P I J).toRGraph z x b ρ).unique
    (hasDerivAt_score_of_ambiguous P I J z x b ρ hJ hsum)

theorem subgraphMarginal_completion_of_ambiguous (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hsum : (∑ i, b i) = 1) :
    subgraphMarginal (AmbiguousModel.model P I J).toRGraph z x b ρ =
      AmbiguityDeletion.cubicMarginal (coefficientB S I z x b) (coefficientC z b)
        (ambiguousCoefficientU J b) ρ := by
  have heuler := subgraph_euler (AmbiguousModel.model P I J).toRGraph z x b ρ
  rw [subgraphSlope_completion_of_ambiguous P I J z x b ρ hJ hsum, subgraphScore_completion,
    score_eq_cubic_of_ambiguous P I J z x b ρ hJ hsum] at heuler
  linarith only [heuler, AmbiguityDeletion.cubic_euler (ambiguousCoefficientA P z x)
    (coefficientB S I z x b) (coefficientC z b) (ambiguousCoefficientU J b) ρ]

end PhysicalDeletionPolynomial

end TuranUniversality.StructuralThree
