module

public import TuranUniversality.StructuralThree.MacroPolarization
public import TuranUniversality.StructuralThree.CorrectionCurvature
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # Actual derivatives along affine lines in the macro coordinates

The explicit variations are connected to `HasDerivAt` and to the iterated
ordinary derivative. Thus the polarization expressions describe genuine
second derivatives, rather than only a formal quadratic expression.
-/

namespace TuranUniversality.StructuralThree.MacroLineDerivatives

open scoped BigOperators
open MacroPolarization

universe u v

noncomputable def affine {V : Type u} (x dx : V → ℝ) (t : ℝ) : V → ℝ :=
  fun i => x i + t * dx i

@[simp] theorem affine_zero {V : Type u} (x dx : V → ℝ) : affine x dx 0 = x := by
  funext i
  simp [affine]

theorem affine_apply_hasDerivAt {V : Type u} (x dx : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun u => affine x dx u i) (dx i) t := by
  simpa only [affine, one_mul, zero_add] using
    (hasDerivAt_const t (x i)).fun_add ((hasDerivAt_id' t).mul_const (dx i))

theorem typeMass_affine {V : Type u} [Fintype V] (x dx : V → ℝ) (t : ℝ) :
    typeMass (affine x dx t) = typeMass x + t * typeMass dx := by
  simp only [typeMass, affine, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem typeMass_affine_hasDerivAt {V : Type u} [Fintype V]
    (x dx : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => typeMass (affine x dx u)) (typeMass dx) t :=
  HasDerivAt.fun_sum fun i _ => affine_apply_hasDerivAt x dx t i

private theorem sum_squares_hasDerivAt {V : Type u} [Fintype V]
    (x dx : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, (affine x dx u i) ^ 2)
      (2 * ∑ i, affine x dx t i * dx i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (affine_apply_hasDerivAt x dx t i).fun_pow 2)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Finset.mul_sum, mul_assoc] using h

private theorem sum_cubes_hasDerivAt {V : Type u} [Fintype V]
    (x dx : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, (affine x dx u i) ^ 3)
      (3 * ∑ i, (affine x dx t i) ^ 2 * dx i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (affine_apply_hasDerivAt x dx t i).fun_pow 3)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, Finset.mul_sum, mul_assoc] using h

private theorem sum_linear_direction_hasDerivAt {V : Type u} [Fintype V]
    (x dx : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, affine x dx u i * dx i) (∑ i, (dx i) ^ 2) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (affine_apply_hasDerivAt x dx t i).mul_const (dx i))
  simpa only [pow_two] using h

private theorem sum_square_direction_hasDerivAt {V : Type u} [Fintype V]
    (x dx : V → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, (affine x dx u i) ^ 2 * dx i)
      (2 * ∑ i, affine x dx t i * (dx i) ^ 2) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((affine_apply_hasDerivAt x dx t i).fun_pow 2).mul_const (dx i))
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Finset.mul_sum, pow_two, mul_assoc] using h

variable {Roots : Type u} {Kinds : Type v} [Fintype Roots] [Fintype Kinds]

noncomputable def baseFirstVariation (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) : ℝ :=
  -(typeMass y) ^ 2 * typeMass dy / 2 -
    typeMass dy / 2 * (∑ r, (z r) ^ 2) -
    (1 + typeMass y) * (∑ r, z r * dz r) + (∑ r, (z r) ^ 2 * dz r) +
    typeMass dy / 2 * (∑ A, (y A) ^ 2) -
    (1 - typeMass y) * (∑ A, y A * dy A)

/-- The first derivative is computed on the entire affine line. -/
theorem base_line_hasDerivAt (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => basePolynomial (affine z dz u) (affine y dy u))
      (baseFirstVariation (affine z dz t) (affine y dy t) dz dy) t := by
  have hv := typeMass_affine_hasDerivAt y dy t
  have hz₂ := sum_squares_hasDerivAt z dz t
  have hz₃ := sum_cubes_hasDerivAt z dz t
  have hy₂ := sum_squares_hasDerivAt y dy t
  have hplus := (hasDerivAt_const t (1 : ℝ)).fun_add hv
  have hminus := (hasDerivAt_const t (1 : ℝ)).fun_sub hv
  have h := ((((hasDerivAt_const t (1 / 6 : ℝ)).fun_sub ((hv.fun_pow 3).div_const 6)).fun_sub
    ((hplus.div_const 2).fun_mul hz₂)).fun_add (hz₃.div_const 3)).fun_sub
      ((hminus.div_const 2).fun_mul hy₂)
  convert h using 1
  · rfl
  · dsimp [baseFirstVariation]
    ring

/-- Differentiating the first variation gives the exact second variation
at every point of the affine line. -/
theorem baseFirstVariation_line_hasDerivAt (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => baseFirstVariation (affine z dz u) (affine y dy u) dz dy)
      (baseSecondVariation (affine z dz t) (affine y dy t) dz dy) t := by
  have hv := typeMass_affine_hasDerivAt y dy t
  have hz₂ := sum_squares_hasDerivAt z dz t
  have hy₂ := sum_squares_hasDerivAt y dy t
  have hzd := sum_linear_direction_hasDerivAt z dz t
  have hzd₂ := sum_square_direction_hasDerivAt z dz t
  have hyd := sum_linear_direction_hasDerivAt y dy t
  have hplus := (hasDerivAt_const t (1 : ℝ)).fun_add hv
  have hminus := (hasDerivAt_const t (1 : ℝ)).fun_sub hv
  have h₁ := (((hv.fun_pow 2).mul_const (typeMass dy)).div_const 2).fun_neg
  have h₂ := (h₁.fun_sub (hz₂.const_mul (typeMass dy / 2))).fun_sub (hplus.fun_mul hzd)
  have h₃ := (h₂.fun_add hzd₂).fun_add (hy₂.const_mul (typeMass dy / 2))
  have h := h₃.fun_sub (hminus.fun_mul hyd)
  convert h using 1
  · funext u
    dsimp [baseFirstVariation]
    ring
  · dsimp [baseSecondVariation]
    ring

theorem base_hasDerivAt_deriv (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun u => basePolynomial (affine z dz u) (affine y dy u)))
      (baseSecondVariation (affine z dz t) (affine y dy t) dz dy) t := by
  have hderiv : deriv (fun u => basePolynomial (affine z dz u) (affine y dy u)) =
      fun u => baseFirstVariation (affine z dz u) (affine y dy u) dz dy := by
    funext u
    exact (base_line_hasDerivAt z y dz dy u).deriv
  rw [hderiv]
  exact baseFirstVariation_line_hasDerivAt z y dz dy t

theorem base_hasDerivAt_deriv_zero (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) :
    HasDerivAt (deriv (fun u => basePolynomial (affine z dz u) (affine y dy u)))
      (baseSecondVariation z y dz dy) 0 := by
  simpa only [affine_zero] using base_hasDerivAt_deriv z y dz dy 0

theorem base_second_derivative_zero (z : Roots → ℝ) (y : Kinds → ℝ)
    (dz : Roots → ℝ) (dy : Kinds → ℝ) :
    deriv (deriv (fun u => basePolynomial (affine z dz u) (affine y dy u))) 0 =
      baseSecondVariation z y dz dy :=
  (base_hasDerivAt_deriv_zero z y dz dy).deriv

end TuranUniversality.StructuralThree.MacroLineDerivatives

namespace TuranUniversality.StructuralThree.MacroLineDerivatives

open scoped BigOperators

universe u v w

private theorem module_polarization_affine {Kinds : Type v} [DecidableEq Kinds]
    (M : ModuleData Kinds) (y dy : Kinds → ℝ) (t : ℝ) :
    M.polarization (affine y dy t) dy =
      M.polarization y dy + t * (2 * M.correction dy) := by
  simp only [ModuleData.polarization, ModuleData.correction, affine, add_mul, mul_add,
    Finset.sum_add_distrib, pow_two, mul_assoc, ← Finset.mul_sum]
  ring

theorem module_correction_line_hasDerivAt {Kinds : Type v} [DecidableEq Kinds]
    (M : ModuleData Kinds) (y dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => M.correction (affine y dy u))
      (M.polarization (affine y dy t) dy) t := by
  have heq : (fun u => M.correction (affine y dy u)) =
      fun u => M.correction y + u * M.polarization y dy + u ^ 2 * M.correction dy := by
    funext u
    exact M.correction_add_mul y dy u
  rw [heq]
  have h := ((hasDerivAt_const t (M.correction y)).fun_add
    ((hasDerivAt_id' t).mul_const (M.polarization y dy))).fun_add
      (((hasDerivAt_id' t).fun_pow 2).mul_const (M.correction dy))
  convert h using 1
  dsimp
  rw [module_polarization_affine]
  ring

theorem module_polarization_line_hasDerivAt {Kinds : Type v} [DecidableEq Kinds]
    (M : ModuleData Kinds) (y dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => M.polarization (affine y dy u) dy) (2 * M.correction dy) t := by
  have heq : (fun u => M.polarization (affine y dy u) dy) =
      fun u => M.polarization y dy + u * (2 * M.correction dy) := by
    funext u
    exact module_polarization_affine M y dy u
  rw [heq]
  simpa only [one_mul, zero_add] using
    (hasDerivAt_const t (M.polarization y dy)).fun_add
      ((hasDerivAt_id' t).mul_const (2 * M.correction dy))

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

omit [Fintype Modules] in
theorem moduleWeight_affine_hasDerivAt (S : ScalarData Roots Kinds Modules)
    (z dz : Roots → ℝ) (t : ℝ) (e : Modules) :
    HasDerivAt (fun u => S.moduleWeight (affine z dz u) e) (S.moduleWeight dz e) t :=
  HasDerivAt.fun_sum fun i _ => affine_apply_hasDerivAt z dz t i

noncomputable def correctionFirstVariation (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) : ℝ :=
  ∑ e, (S.moduleWeight dz e * (S.modules e).correction y +
    S.moduleWeight z e * (S.modules e).polarization y dy)

theorem correction_line_hasDerivAt (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => S.correction (affine z dz u) (affine y dy u))
      (correctionFirstVariation S (affine z dz t) (affine y dy t) dz dy) t := by
  unfold ScalarData.correction correctionFirstVariation
  exact HasDerivAt.fun_sum fun e _ =>
    (moduleWeight_affine_hasDerivAt S z dz t e).fun_mul
      (module_correction_line_hasDerivAt (S.modules e) y dy t)

theorem correctionFirstVariation_line_hasDerivAt (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (fun u => correctionFirstVariation S (affine z dz u) (affine y dy u) dz dy)
      (S.correctionSecondVariation (affine z dz t) (affine y dy t) dz dy) t := by
  unfold correctionFirstVariation
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun e _ =>
    ((module_correction_line_hasDerivAt (S.modules e) y dy t).const_mul
      (S.moduleWeight dz e)).fun_add
      ((moduleWeight_affine_hasDerivAt S z dz t e).fun_mul
        (module_polarization_line_hasDerivAt (S.modules e) y dy t)))
  convert h using 1
  unfold ScalarData.correctionSecondVariation
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem correction_hasDerivAt_deriv (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun u => S.correction (affine z dz u) (affine y dy u)))
      (S.correctionSecondVariation (affine z dz t) (affine y dy t) dz dy) t := by
  have hderiv : deriv (fun u => S.correction (affine z dz u) (affine y dy u)) =
      fun u => correctionFirstVariation S (affine z dz u) (affine y dy u) dz dy := by
    funext u
    exact (correction_line_hasDerivAt S z y dz dy u).deriv
  rw [hderiv]
  exact correctionFirstVariation_line_hasDerivAt S z y dz dy t

theorem correction_hasDerivAt_deriv_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) :
    HasDerivAt (deriv (fun u => S.correction (affine z dz u) (affine y dy u)))
      (S.correctionSecondVariation z y dz dy) 0 := by
  simpa only [affine_zero] using correction_hasDerivAt_deriv S z y dz dy 0

theorem correction_second_derivative_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) :
    deriv (deriv (fun u => S.correction (affine z dz u) (affine y dy u))) 0 =
      S.correctionSecondVariation z y dz dy :=
  (correction_hasDerivAt_deriv_zero S z y dz dy).deriv

end TuranUniversality.StructuralThree.MacroLineDerivatives

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open MacroPolarization MacroLineDerivatives

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The entire affine line stays on the block-constant mass-one hyperplane
when the direction is block-constant and has zero total mass. -/
theorem phi_line_eq_base_add_correction (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (hz : S.BlockConstant z) (hdz : S.BlockConstant dz)
    (hmass : rootMass z + typeMass y = 1)
    (htangent : rootMass dz + typeMass dy = 0) :
    (fun t => S.phi (affine z dz t) (affine y dy t)) =
      fun t => basePolynomial (affine z dz t) (affine y dy t) +
        S.correction (affine z dz t) (affine y dy t) := by
  funext t
  apply S.phi_eq_base_add_correction
  · intro i j hij
    change z i + t * dz i = z j + t * dz j
    rw [hz i j hij, hdz i j hij]
  · calc
      rootMass (affine z dz t) + typeMass (affine y dy t) =
          (rootMass z + typeMass y) + t * (rootMass dz + typeMass dy) := by
        simp only [rootMass, typeMass, affine, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      _ = 1 := by rw [hmass, htangent]; ring

/-- The second variation is the genuine derivative of the first derivative
of the actual macro polynomial on every admissible affine tangent line. -/
theorem phi_hasDerivAt_deriv_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (hz : S.BlockConstant z) (hdz : S.BlockConstant dz)
    (hmass : rootMass z + typeMass y = 1)
    (htangent : rootMass dz + typeMass dy = 0) :
    HasDerivAt (deriv (fun t => S.phi (affine z dz t) (affine y dy t)))
      (baseSecondVariation z y dz dy + S.correctionSecondVariation z y dz dy) 0 := by
  have hderiv : deriv (fun t => S.phi (affine z dz t) (affine y dy t)) =
      fun t => deriv (fun u => basePolynomial (affine z dz u) (affine y dy u)) t +
        deriv (fun u => S.correction (affine z dz u) (affine y dy u)) t := by
    rw [S.phi_line_eq_base_add_correction z y dz dy hz hdz hmass htangent]
    funext t
    exact ((base_line_hasDerivAt z y dz dy t).differentiableAt.hasDerivAt.fun_add
      (correction_line_hasDerivAt S z y dz dy t).differentiableAt.hasDerivAt).deriv
  rw [hderiv]
  exact (base_hasDerivAt_deriv_zero z y dz dy).fun_add
    (correction_hasDerivAt_deriv_zero S z y dz dy)

theorem phi_second_derivative_zero (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ)
    (hz : S.BlockConstant z) (hdz : S.BlockConstant dz)
    (hmass : rootMass z + typeMass y = 1)
    (htangent : rootMass dz + typeMass dy = 0) :
    deriv (deriv (fun t => S.phi (affine z dz t) (affine y dy t))) 0 =
      baseSecondVariation z y dz dy + S.correctionSecondVariation z y dz dy :=
  (S.phi_hasDerivAt_deriv_zero z y dz dy hz hdz hmass htangent).deriv

end TuranUniversality.StructuralThree.ScalarData
