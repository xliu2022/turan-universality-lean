module

public import TuranUniversality.StructuralThree.OrdinaryWordHalting
public import TuranUniversality.StructuralThree.StructuralFixedParameters
public import TuranUniversality.StructuralThree.MacroStrictUpper

@[expose] public section

/-! # A fixed actual algebraic threshold and ordinary nonhalting upper bound

All finite parameters, type padding, codes, module lengths, localization
bounds, macro uniqueness and algebraicity have been proved to exist. The
nonhalting upper bound below has no additional construction or numerical
hypotheses. Reverse inequalities and the full structural V5 theorem remain
separate assertions.
-/

namespace TuranUniversality.StructuralThree.FixedOrdinaryUpper

open TuranUniversality.Computation StructuralFixedParameters

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

noncomputable def family (β : BinaryWord) : Finset (FiniteGraph 3) :=
  OrdinaryWordHalting.family fixed.padding fixed.scalar β

noncomputable def theta : ℝ := fixed.theta

theorem theta_algebraic : IsAlgebraic ℚ theta := fixed.theta_algebraic

theorem theta_bounds : (3:ℝ)/4 < theta ∧ theta < 1 := by
  refine ⟨fixed.theta_gt_three_quarters, ?_⟩
  apply fixed.scalar.six_macroMaximum_lt_one
  have h := fixed.thresholds.ambiguity.reference_size
  have hm := fixed.thresholds.ambiguity.kinds_pos
  unfold referenceErrorConstant at h
  omega

/-- The actual fixed family satisfies the literal nonhalting upper bound. -/
theorem nonhalting_upper (β : BinaryWord) (hβ : ¬ WordHalts β) :
    familyTuranDensity (family β) ≤ theta :=
  OrdinaryWordHalting.density_le_of_not_wordHalts fixed.padding fixed.scalar fixed.modules
    (2*fixed.moduleHalf) (2*fixed.moduleHalf) fixed.thresholds β hβ

theorem density_excess_halts (β : BinaryWord)
    (hβ : theta < familyTuranDensity (family β)) : WordHalts β :=
  OrdinaryWordHalting.wordHalts_of_density_gt fixed.padding fixed.scalar fixed.modules
    (2*fixed.moduleHalf) (2*fixed.moduleHalf) fixed.thresholds β hβ

end TuranUniversality.StructuralThree.FixedOrdinaryUpper
