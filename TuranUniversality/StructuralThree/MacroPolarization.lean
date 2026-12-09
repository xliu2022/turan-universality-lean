module

public import TuranUniversality.StructuralThree.RootScalar

@[expose] public section

/-! # Exact midpoint polarization of the macro polynomial body

On the block-constant probability hyperplane, the actual macro polynomial
is the explicit cubic body below plus its actual module correction. The
body has an exact midpoint identity for arbitrary real root and type
coordinates. No sign, localization, or concavity assumption is needed for
that identity.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

namespace MacroPolarization

universe u v

noncomputable def midpoint {V : Type u} (x₀ x₁ : V → ℝ) : V → ℝ :=
  fun i => (x₀ i + x₁ i) / 2

def direction {V : Type u} (x₀ x₁ : V → ℝ) : V → ℝ :=
  fun i => x₁ i - x₀ i

variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [Fintype Kinds]

noncomputable def basePolynomial (z : Roots → ℝ) (y : Kinds → ℝ) : ℝ :=
  1 / 6 - (typeMass y) ^ 3 / 6 - (1 + typeMass y) / 2 * (∑ r, (z r) ^ 2) +
    (∑ r, (z r) ^ 3) / 3 - (1 - typeMass y) / 2 * (∑ A, (y A) ^ 2)

/-- The quadratic variation of the explicit cubic body, evaluated at the
midpoint when used in `base_midpoint_identity`. -/
noncomputable def baseSecondVariation (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) : ℝ :=
  -typeMass y * (typeMass dy) ^ 2 - (1 + typeMass y) * (∑ r, (dz r) ^ 2) -
    2 * typeMass dy * (∑ r, z r * dz r) + 2 * (∑ r, z r * (dz r) ^ 2) -
    (1 - typeMass y) * (∑ A, (dy A) ^ 2) +
      2 * typeMass dy * (∑ A, y A * dy A)

omit [Fintype Roots] in
theorem typeMass_midpoint (y₀ y₁ : Kinds → ℝ) :
    typeMass (midpoint y₀ y₁) = (typeMass y₀ + typeMass y₁) / 2 := by
  simp only [typeMass, midpoint, ← Finset.sum_div, Finset.sum_add_distrib]

omit [Fintype Roots] in
theorem typeMass_direction (y₀ y₁ : Kinds → ℝ) :
    typeMass (direction y₀ y₁) = typeMass y₁ - typeMass y₀ := by
  simp only [typeMass, direction, Finset.sum_sub_distrib]

private theorem mass_midpoint_identity (v₀ v₁ : ℝ) :
    (1 / 6 - ((v₀ + v₁) / 2) ^ 3 / 6) -
      ((1 / 6 - v₀ ^ 3 / 6) + (1 / 6 - v₁ ^ 3 / 6)) / 2 =
        -(-((v₀ + v₁) / 2) * (v₁ - v₀) ^ 2) / 8 := by ring

private theorem root_midpoint_identity (v₀ v₁ x₀ x₁ : ℝ) :
    (-(1 + (v₀ + v₁) / 2) / 2 * ((x₀ + x₁) / 2) ^ 2 +
      ((x₀ + x₁) / 2) ^ 3 / 3) -
      ((-(1 + v₀) / 2 * x₀ ^ 2 + x₀ ^ 3 / 3) +
        (-(1 + v₁) / 2 * x₁ ^ 2 + x₁ ^ 3 / 3)) / 2 =
      (-(-(1 + (v₀ + v₁) / 2) * (x₁ - x₀) ^ 2 -
        2 * (v₁ - v₀) * ((x₀ + x₁) / 2) * (x₁ - x₀) +
        2 * ((x₀ + x₁) / 2) * (x₁ - x₀) ^ 2)) / 8 := by ring

private theorem type_midpoint_identity (v₀ v₁ x₀ x₁ : ℝ) :
    -(1 - (v₀ + v₁) / 2) / 2 * ((x₀ + x₁) / 2) ^ 2 -
      (-(1 - v₀) / 2 * x₀ ^ 2 + -(1 - v₁) / 2 * x₁ ^ 2) / 2 =
      (-(-(1 - (v₀ + v₁) / 2) * (x₁ - x₀) ^ 2 +
        2 * (v₁ - v₀) * ((x₀ + x₁) / 2) * (x₁ - x₀))) / 8 := by ring

/-- The exact midpoint gap of the cubic body is minus one eighth of its
quadratic variation. The direction is the full endpoint difference. -/
theorem base_midpoint_identity (z₀ z₁ : Roots → ℝ) (y₀ y₁ : Kinds → ℝ) :
    basePolynomial (midpoint z₀ z₁) (midpoint y₀ y₁) -
      (basePolynomial z₀ y₀ + basePolynomial z₁ y₁) / 2 =
        -baseSecondVariation (midpoint z₀ z₁) (midpoint y₀ y₁)
          (direction z₀ z₁) (direction y₀ y₁) / 8 := by
  have hmass := mass_midpoint_identity (typeMass y₀) (typeMass y₁)
  have hroot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun r _ => root_midpoint_identity (typeMass y₀) (typeMass y₁) (z₀ r) (z₁ r))
  have htype := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun A _ => type_midpoint_identity (typeMass y₀) (typeMass y₁) (y₀ A) (y₁ A))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_div, mul_assoc, ← Finset.mul_sum] at hroot htype
  unfold basePolynomial baseSecondVariation
  rw [typeMass_midpoint, typeMass_direction]
  simp only [midpoint, direction]
  linarith only [hmass, hroot, htype]

end MacroPolarization

namespace ScalarData

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The actual macro polynomial reduces to the explicit cubic body plus
its actual module correction on the block-constant probability hyperplane.
This identity also permits signed weights and empty root carriers. -/
theorem phi_eq_base_add_correction (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hz : S.BlockConstant z)
    (hmass : rootMass z + typeMass y = 1) :
    S.phi z y = MacroPolarization.basePolynomial z y + S.correction z y := by
  have h₃ := elementary_third_identity (Finset.univ : Finset Roots) z
  have h₂ := elementary_second_identity (Finset.univ : Finset Kinds) y
  change 6 * elementary Finset.univ z 3 = (rootMass z) ^ 3 -
    3 * rootMass z * (∑ r, (z r) ^ 2) + 2 * ∑ r, (z r) ^ 3 at h₃
  change 2 * elementary Finset.univ y 2 = (typeMass y) ^ 2 -
    ∑ A, (y A) ^ 2 at h₂
  have he₃ : elementary Finset.univ z 3 =
      ((rootMass z) ^ 3 - 3 * rootMass z * (∑ r, (z r) ^ 2) +
        2 * ∑ r, (z r) ^ 3) / 6 := by linarith only [h₃]
  have he₂ : elementary Finset.univ y 2 =
      ((typeMass y) ^ 2 - ∑ A, (y A) ^ 2) / 2 := by linarith only [h₂]
  have hs : rootMass z = 1 - typeMass y := by linarith only [hmass]
  unfold phi
  simp_rw [S.codeCoefficient_blockConstant z hz]
  rw [← Finset.mul_sum, he₃, he₂]
  change _ + ((rootMass z) ^ 2 / 2 - ∑ r, (z r) ^ 2) * typeMass y + _ + _ = _
  rw [hs]
  unfold MacroPolarization.basePolynomial
  ring

end ScalarData

end TuranUniversality.StructuralThree
