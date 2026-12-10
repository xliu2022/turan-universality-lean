module

public import TuranUniversality.StructuralThree.ClockedFixedParameters
public import TuranUniversality.StructuralThree.RootCliquePinning

@[expose] public section

/-! # The fixed clocked root frame dominates the actual inner clique bound -/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted TuranUniversality.Computation Effective

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

theorem self_le_choose_three {h : ℕ} (hh : 4 ≤ h) : h ≤ h.choose 3 := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hc : 0 < k.choose 2 := Nat.choose_pos (by omega)
    rw [Nat.choose_succ_succ]
    change k+1 ≤ k.choose 2+k.choose 3
    omega

theorem Parameters.root_frame_large (p : Parameters) :
    2*(ConcreteInnerGap.cliqueOrder universalInterpreter-1) < Fintype.card p.Roots := by
  let h := ConcreteInnerGap.cliqueOrder universalInterpreter
  let c : ℝ := h.choose 3
  let m : ℝ := Fintype.card p.PhysicalKinds
  let q : ℝ := Fintype.card p.Roots
  have hh : 4 ≤ h := ConcreteInnerGap.cliqueOrder_ge_four universalInterpreter
  have hhc : h ≤ h.choose 3 := self_le_choose_three hh
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show 3 ≤ h by omega)
  have heps : OrdinaryConcreteDeclaredReduction.epsilon = 1/(6*c) := by
    unfold OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
      ConcreteInnerGap.upperCoefficient
    change (1:ℝ)/6-(1-1/c)/6 = 1/(6*c)
    field_simp
    ring
  have hmass := p.thresholds.ambiguity.epsilon_mass
  rw [heps] at hmass
  change 2 ≤ (1/(6*c))*m at hmass
  have hmass' : 2 ≤ m/(6*c) := by
    calc
      2 ≤ (1/(6*c))*m := hmass
      _ = m/(6*c) := by ring
  have hm : 12*c ≤ m := by
    have hraw : 2*(6*c) ≤ m := (le_div_iff₀ (mul_pos (by norm_num) hc)).mp hmass'
    linarith only [hraw]
  have hcard : (h:ℝ) ≤ c := by
    change (h:ℝ) ≤ (h.choose 3:ℝ)
    exact_mod_cast hhc
  have hroot := p.admissible.curvature_base
  change 64*m+16 ≤ q at hroot
  have hq : 2*(h:ℝ) < q := by nlinarith only [hcard, hm, hroot, hc]
  have hnat : 2*h < Fintype.card p.Roots := by
    change 2*(h:ℝ) < (Fintype.card p.Roots:ℝ) at hq
    exact_mod_cast hq
  dsimp [h] at hnat
  omega

end TuranUniversality.StructuralThree.ClockedFixedParameters
