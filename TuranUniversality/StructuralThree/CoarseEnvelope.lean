module

public import TuranUniversality.StructuralThree.TypedModel
public import Mathlib.Analysis.Real.Sqrt

/-! # The first localization bound for actual typed three-graphs

The root triples, matching-code root links, and arbitrary actual one-root
links are bounded separately.  The only supplied score estimate concerns the
actual inner graph.  Expanding the resulting cubic on the probability
hyperplane gives the V5 coarse envelope and its first mass bound.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.CoarseEnvelope

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [DecidableEq Roots] [Fintype Roots] [DecidableEq Data] [Fintype Data]
  [DecidableEq Kinds] [Fintype Kinds]

/-- An actual simple pair link has at most half the squared total mass. -/
theorem pairLink_bound (L : Finset (Finset Data))
    (hL : ∀ p ∈ L, p.card = 2) (x : Data → ℝ) (hx : ∀ d, 0 ≤ x d) :
    (∑ p ∈ L, ∏ d ∈ p, x d) ≤ (∑ d, x d) ^ 2 / 2 := by
  apply le_trans _ (root_pairs_bound Finset.univ x)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL p hp⟩
  · exact fun p _ _ => Finset.prod_nonneg fun d _ => hx d

theorem code_sum_bound (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (z : Roots → ℝ) (x : Data → ℝ) (hq : 0 < Fintype.card Roots)
    (hx : ∀ d, 0 ≤ x d) :
    (∑ A, codeCoefficient C z A * (typePartition kind).mass x A) ≤
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (∑ d, x d) := by
  rw [← sum_by_types]
  calc
    (∑ d, x d * codeCoefficient C z (kind d)) ≤
        ∑ d, x d * (coeffB (Fintype.card Roots) * (rootMass z) ^ 2) :=
      Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (codeCoefficient_le C z (kind d) hq) (hx d)
    _ = _ := by rw [← Finset.sum_mul]; ring

omit [DecidableEq Roots] in
theorem one_root_sum_bound (L : Roots → Finset (Finset Data))
    (hL : ∀ r p, p ∈ L r → p.card = 2)
    (z : Roots → ℝ) (x : Data → ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    (∑ r, z r * ∑ p ∈ L r, ∏ d ∈ p, x d) ≤
      rootMass z * (∑ d, x d) ^ 2 / 2 := by
  calc
    _ ≤ ∑ r, z r * ((∑ d, x d) ^ 2 / 2) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (pairLink_bound (L r) (hL r) x hx) (hz r)
    _ = _ := by rw [← Finset.sum_mul]; unfold rootMass; ring

/-- The coarse budget is derived from the actual four edge shapes. -/
theorem typedModel_bound (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hinner : J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3) :
    (TypedModel.model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x) ≤
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 +
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 * (∑ d, x d) +
      rootMass z * (∑ d, x d) ^ 2 / 2 + (1 / 6 - ε) * (∑ d, x d) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z := by
  rw [TypedModel.edgePolynomial]
  have h3 := root_triples_bound z hq hz
  have h2 := code_sum_bound C kind z x (by omega) hx
  have h1 := one_root_sum_bound L hL z x hz hx
  linarith

/-- The exact cubic algebra on the total-mass-one hyperplane. -/
theorem cubic_expansion (q s t ε V : ℝ) (hq : q ≠ 0) (hmass : s + t = 1) :
    coeffA q * s ^ 3 + coeffB q * s ^ 2 * t + s * t ^ 2 / 2 +
        (1 / 6 - ε) * t ^ 3 - s / 12 * V =
      coeffA q + (q - 2) / (2 * q ^ 2) * t + (q + 2) / (2 * q ^ 2) * t ^ 2 -
        (ε + 1 / (2 * q) + 1 / (3 * q ^ 2)) * t ^ 3 - s / 12 * V := by
  have hs : s = 1 - t := by linarith
  rw [hs]
  unfold coeffA coeffB
  field_simp
  ring

/-- The simpler coefficients dominate the exact ones for every `q ≥ 2` and
nonnegative data mass.  No bound on the data mass is needed here. -/
theorem expanded_le_relaxed (q s t ε V : ℝ) (hq : 2 ≤ q) (ht : 0 ≤ t) :
    coeffA q + (q - 2) / (2 * q ^ 2) * t + (q + 2) / (2 * q ^ 2) * t ^ 2 -
        (ε + 1 / (2 * q) + 1 / (3 * q ^ 2)) * t ^ 3 - s / 12 * V ≤
      coeffA q + t / (2 * q) + t ^ 2 / q - ε * t ^ 3 - s / 12 * V := by
  have hqpos : 0 < q := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hqpos
  have hdiff :
      (coeffA q + t / (2 * q) + t ^ 2 / q - ε * t ^ 3 - s / 12 * V) -
        (coeffA q + (q - 2) / (2 * q ^ 2) * t + (q + 2) / (2 * q ^ 2) * t ^ 2 -
          (ε + 1 / (2 * q) + 1 / (3 * q ^ 2)) * t ^ 3 - s / 12 * V) =
      t * (6 + 3 * (q - 2) * t + (3 * q + 2) * t ^ 2) / (6 * q ^ 2) := by
    field_simp
    ring
  have hrem : 0 ≤ t * (6 + 3 * (q - 2) * t + (3 * q + 2) * t ^ 2) /
      (6 * q ^ 2) := by
    have hqm : 0 ≤ q - 2 := by linarith
    positivity
  rw [← hdiff] at hrem
  linarith

theorem typedModel_expanded_bound (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1)
    (hinner : J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3) :
    (TypedModel.model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x) ≤
      coeffA (Fintype.card Roots) +
      ((Fintype.card Roots : ℝ) - 2) / (2 * (Fintype.card Roots : ℝ) ^ 2) * (∑ d, x d) +
      ((Fintype.card Roots : ℝ) + 2) / (2 * (Fintype.card Roots : ℝ) ^ 2) * (∑ d, x d) ^ 2 -
      (ε + 1 / (2 * (Fintype.card Roots : ℝ)) +
        1 / (3 * (Fintype.card Roots : ℝ) ^ 2)) * (∑ d, x d) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z := by
  have hb := typedModel_bound C kind L hL J z x ε hq hz hx hinner
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card Roots ≠ 0 by omega)
  rwa [cubic_expansion _ _ _ ε _ hq0 hmass] at hb

theorem typedModel_relaxed_bound (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1)
    (hinner : J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3) :
    (TypedModel.model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x) ≤
      coeffA (Fintype.card Roots) + (∑ d, x d) / (2 * (Fintype.card Roots : ℝ)) +
      (∑ d, x d) ^ 2 / (Fintype.card Roots : ℝ) - ε * (∑ d, x d) ^ 3 -
      rootMass z / 12 * rootVariance Finset.univ z := by
  apply (typedModel_expanded_bound C kind L hL J z x ε hq hz hx hmass hinner).trans
  exact expanded_le_relaxed _ _ _ ε _
    (by exact_mod_cast (show 2 ≤ Fintype.card Roots by omega))
    (Finset.sum_nonneg fun d _ => hx d)

/-- The first localization consequence for the actual graph: above the root-only
baseline, its total data mass has the required `q⁻¹/²` bound. -/
theorem typedModel_dataMass_sq_le (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1) (hε : 0 < ε)
    (hinner : J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3)
    (hscore : coeffA (Fintype.card Roots) ≤
      (TypedModel.model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x)) :
    (∑ d, x d) ^ 2 ≤ 3 / (2 * ε * (Fintype.card Roots : ℝ)) := by
  let t : ℝ := ∑ d, x d
  let q : ℝ := Fintype.card Roots
  have ht : 0 ≤ t := Finset.sum_nonneg fun d _ => hx d
  have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hqpos : 0 < q := by
    dsimp [q]
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hV : 0 ≤ rootVariance Finset.univ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hloss : 0 ≤ rootMass z / 12 * rootVariance Finset.univ z := by positivity
  have hb := typedModel_relaxed_bound C kind L hL J z x ε hq hz hx hmass hinner
  change _ ≤ coeffA q + t / (2 * q) + t ^ 2 / q - ε * t ^ 3 -
    rootMass z / 12 * rootVariance Finset.univ z at hb
  have hcube : ε * t ^ 3 ≤ t / (2 * q) + t ^ 2 / q := by
    change coeffA q ≤ _ at hscore
    linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht2q : t ^ 2 / q ≤ t / q := div_le_div_of_nonneg_right ht2 hqpos.le
  have hlinear : ε * t ^ 3 ≤ 3 * t / (2 * q) := by
    have heq : t / (2 * q) + t / q = 3 * t / (2 * q) := by ring
    linarith
  change t ^ 2 ≤ 3 / (2 * ε * q)
  by_cases hzero : t = 0
  · rw [hzero]
    simpa using (show (0 : ℝ) ≤ 3 / (2 * ε * q) by positivity)
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    have hcancel : ε * t ^ 2 ≤ 3 / (2 * q) := by
      apply (mul_le_mul_iff_right₀ htpos).mp
      convert hlinear using 1 <;> ring
    apply (le_div_iff₀ (by positivity : 0 < 2 * ε * q)).mpr
    have hclear := (le_div_iff₀ (by positivity : 0 < 2 * q)).mp hcancel
    convert hclear using 1
    ring

theorem typedModel_dataMass_le_sqrt (C : CodeSystem Roots Kinds) (kind : Data → Kinds)
    (L : Roots → Finset (Finset Data)) (hL : ∀ r p, p ∈ L r → p.card = 2)
    (J : RGraph Data 3) (z : Roots → ℝ) (x : Data → ℝ) (ε : ℝ)
    (hq : 8 ≤ Fintype.card Roots) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d)
    (hmass : rootMass z + (∑ d, x d) = 1) (hε : 0 < ε)
    (hinner : J.edgePolynomial x ≤ (1 / 6 - ε) * (∑ d, x d) ^ 3)
    (hscore : coeffA (Fintype.card Roots) ≤
      (TypedModel.model C kind L hL J).toRGraph.edgePolynomial (Sum.elim z x)) :
    (∑ d, x d) ≤ Real.sqrt (3 / (2 * ε * (Fintype.card Roots : ℝ))) :=
  Real.le_sqrt_of_sq_le
    (typedModel_dataMass_sq_le C kind L hL J z x ε hq hz hx hmass hε hinner hscore)

end TuranUniversality.StructuralThree.CoarseEnvelope
