module

public import TuranUniversality.StructuralThree.MacroOptimization
public import TuranUniversality.StructuralThree.PolynomialCalculus

@[expose] public section

/-! # Strict curvature in every nonzero admissible direction

The earlier quantitative bound controls the full sum of squared coordinates.
Consequently it is strictly negative on every nonzero block-constant direction
of total mass zero. This is the analytic input for the algebraicity bridge.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

theorem sum_sq_pos_of_ne_zero {I : Type u} [Fintype I]
    (d : I → ℝ) (hd : d ≠ 0) : 0 < ∑ i, (d i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i, (d i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hne : (∑ i, (d i) ^ 2) ≠ 0 := by
    intro hzero
    apply hd
    funext i
    have hi : (d i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (d j))).mp hzero i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The genuine second derivative is strictly negative on every nonzero
mass-preserving block-constant direction inside the proved coordinate box. -/
theorem jointPhi_line_second_derivative_neg (S : ScalarData Roots Kinds Modules)
    (p d : Roots ⊕ Kinds → ℝ) (L : ℕ) (hq : 0 < Fintype.card Roots)
    (hp : ProbabilityWeights p) (hpblock : S.BlockConstant (fun r => p (.inl r)))
    (hdblock : S.BlockConstant (fun r => d (.inl r))) (hdmass : ∑ a, d a = 0)
    (hd : d ≠ 0)
    (hbox : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => p (.inl r)) (fun A => p (.inr A)))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    deriv (deriv (fun t => S.jointPhi (PolynomialCalculus.line p d t))) 0 < 0 := by
  have hm : rootMass (fun r => p (.inl r)) + typeMass (fun A => p (.inr A)) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hp.2
  have ht : rootMass (fun r => d (.inl r)) + typeMass (fun A => d (.inr A)) = 0 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hdmass
  have hv : 0 ≤ typeMass (fun A => p (.inr A)) :=
    Finset.sum_nonneg fun A _ => hp.1 (.inr A)
  have hs : rootMass (fun r => p (.inl r)) ≤ 1 := by linarith
  have hb := S.macroSecondVariation_le (fun r => p (.inl r)) (fun A => p (.inr A))
    (fun r => d (.inl r)) (fun A => d (.inr A)) L hq
    (fun r => (hbox.1 r).1) (fun r => (hbox.1 r).2)
    (fun A => (hbox.2 A).1) (fun A => (hbox.2 A).2) hs hL hbase hcorr
  have hnorm : 0 < (∑ A, (d (.inr A)) ^ 2) + ∑ r, (d (.inl r)) ^ 2 := by
    simpa only [Fintype.sum_sum_type, add_comm] using sum_sq_pos_of_ne_zero d hd
  change deriv (deriv (fun t => S.phi
    (MacroLineDerivatives.affine (fun r => p (.inl r)) (fun r => d (.inl r)) t)
    (MacroLineDerivatives.affine (fun A => p (.inr A)) (fun A => d (.inr A)) t))) 0 < 0
  rw [S.phi_second_derivative_zero _ _ _ _ hpblock hdblock hm ht]
  change S.macroSecondVariation _ _ _ _ < 0
  linarith

end ScalarData

end TuranUniversality.StructuralThree
