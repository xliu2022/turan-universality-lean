module

public import TuranUniversality.StructuralSuspension.SuspensionRecovery
public import TuranUniversality.StructuralSuspension.ProfileRecovery

@[expose] public section

/-! # Exact transfer of rigid finite-test separators

Two three-uniform tests of the same order, without isolated vertices or
exact transversals, have the same positive coefficient under balanced
suspension. Thus their actual weighted density difference is multiplied
by that coefficient, preserving signs and constant phase amplitudes.
The finite identities pass to every ordinary limit profile through the
proved continuous suspension map and its rigid-test coordinate formula.
-/

namespace TuranUniversality.StructuralSuspension

universe u v w
variable {U : Type u} {V : Type v} {W : Type w}

/-- The common coefficient for two rigid tests of order `q`. -/
noncomputable def separatorFactor (s q : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s * (3 / (s + 3 : ℝ)) ^ q

theorem separatorFactor_pos (s q : ℕ) : 0 < separatorFactor s q := by
  unfold separatorFactor
  positivity

/-- The finite weighted form of the separator corollary. It applies to
actual suspension graphs with arbitrary real data weights. -/
theorem weightedHomDensity_suspension_separator
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (s : ℕ) (A : RGraph U 3) (B : RGraph V 3) (J : RGraph W 3)
    (hA : A.NoExactTransversal) (hAno : Uniformity.NoIsolates A)
    (hB : B.NoExactTransversal) (hBno : Uniformity.NoIsolates B)
    (horder : Fintype.card U = Fintype.card V) (x : W → ℝ) :
    (A.suspension s).weightedHomDensity (J.suspension s) (RGraph.suspensionWeights s x) -
        (B.suspension s).weightedHomDensity (J.suspension s) (RGraph.suspensionWeights s x) =
      separatorFactor s (Fintype.card U) *
        (A.weightedHomDensity J x - B.weightedHomDensity J x) := by
  rw [weightedHomDensity_suspension_balanced s A J hA hAno x,
    weightedHomDensity_suspension_balanced s B J hB hBno x, ← horder]
  exact (mul_sub _ _ _).symm

theorem weightedHomDensity_suspension_separator_pos_iff
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (s : ℕ) (A : RGraph U 3) (B : RGraph V 3) (J : RGraph W 3)
    (hA : A.NoExactTransversal) (hAno : Uniformity.NoIsolates A)
    (hB : B.NoExactTransversal) (hBno : Uniformity.NoIsolates B)
    (horder : Fintype.card U = Fintype.card V) (x : W → ℝ) :
    0 < (A.suspension s).weightedHomDensity (J.suspension s) (RGraph.suspensionWeights s x) -
        (B.suspension s).weightedHomDensity (J.suspension s) (RGraph.suspensionWeights s x) ↔
      0 < A.weightedHomDensity J x - B.weightedHomDensity J x := by
  rw [weightedHomDensity_suspension_separator s A B J hA hAno hB hBno horder x]
  exact mul_pos_iff_of_pos_left (separatorFactor_pos s _)

namespace SuspensionProfiles

/-- The exact profile form of the manuscript's suspension-separator
corollary. Each suspended test is an actual finite labelled graph. -/
theorem profileMap_separator (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) :
    profileMap s W (suspensionTest s A) - profileMap s W (suspensionTest s B) =
      separatorFactor s A.1 * (W A - W B) := by
  rw [profileMap_suspension s W hW A hA hAno,
    profileMap_suspension s W hW B hB hBno, ← horder]
  exact (mul_sub _ _ _).symm

theorem profileMap_separator_pos_iff (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) :
    0 < profileMap s W (suspensionTest s A) - profileMap s W (suspensionTest s B) ↔
      0 < W A - W B := by
  rw [profileMap_separator s W hW A B hA hAno hB hBno horder]
  exact mul_pos_iff_of_pos_left (separatorFactor_pos s _)

theorem profileMap_separator_neg_iff (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) :
    profileMap s W (suspensionTest s A) - profileMap s W (suspensionTest s B) < 0 ↔
      W A - W B < 0 := by
  rw [profileMap_separator s W hW A B hA hAno hB hBno horder]
  have hc := separatorFactor_pos s A.1
  constructor
  · intro h
    by_contra hn
    have hnon := mul_nonneg hc.le (le_of_not_gt hn)
    linarith
  · exact mul_neg_of_pos_of_neg hc

theorem profileMap_separator_eq_zero_iff (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) :
    profileMap s W (suspensionTest s A) - profileMap s W (suspensionTest s B) = 0 ↔
      W A - W B = 0 := by
  rw [profileMap_separator s W hW A B hA hAno hB hBno horder]
  simp only [mul_eq_zero, (separatorFactor_pos s A.1).ne', false_or]

/-- Constant opposite separator values retain their form, with one
common amplitude multiplied by the positive suspension coefficient. -/
theorem profileMap_separator_values (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) (phase : Bool) (c : ℝ)
    (hval : W A - W B = if phase then -c else c) :
    profileMap s W (suspensionTest s A) - profileMap s W (suspensionTest s B) =
      if phase then -(separatorFactor s A.1 * c) else separatorFactor s A.1 * c := by
  rw [profileMap_separator s W hW A B hA hAno hB hBno horder, hval]
  cases phase <;> simp

/-- The stronger two-coordinate phase vectors `(c,0)` and `(0,c)` also
transfer exactly; zero coordinates do not merely cancel in the separator. -/
theorem profileMap_phase_coordinates (s : ℕ) (W : SetFamily.Profile 3)
    (hW : SetFamily.IsLimitProfile W) (A B : FiniteGraph 3)
    (hA : A.2.NoExactTransversal) (hAno : Uniformity.NoIsolates A.2)
    (hB : B.2.NoExactTransversal) (hBno : Uniformity.NoIsolates B.2)
    (horder : A.1 = B.1) (phase : Bool) (c : ℝ)
    (hfirst : W A = if phase then 0 else c)
    (hsecond : W B = if phase then c else 0) :
    (profileMap s W (suspensionTest s A) =
      if phase then 0 else separatorFactor s A.1 * c) ∧
    (profileMap s W (suspensionTest s B) =
      if phase then separatorFactor s A.1 * c else 0) := by
  rw [profileMap_suspension s W hW A hA hAno,
    profileMap_suspension s W hW B hB hBno, hfirst, hsecond, ← horder]
  cases phase <;> simp [separatorFactor]

end SuspensionProfiles

end TuranUniversality.StructuralSuspension
