module

public import TuranUniversality.StructuralThree.MacroMaximum
public import TuranUniversality.StructuralThree.PolynomialCalculus

@[expose] public section

/-! # Positive macro maxima are interior stationary points

A continuous parameterization with total mass one maps a neighborhood of a
strictly positive point to probability weights. A global maximum therefore
becomes an unconstrained local maximum in these parameters.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators Topology
open Weighted Filter

universe u v w s

/-- Strict positivity of finitely many continuous coordinates persists locally. -/
theorem eventually_positive_coordinates {I : Type u} {V : Type v}
    [TopologicalSpace I] [Fintype V]
    (f : I → V → ℝ) (x : I) (hf : ContinuousAt f x)
    (hpos : ∀ v, 0 < f x v) : ∀ᶠ z in 𝓝 x, ∀ v, 0 < f z v := by
  rw [Filter.eventually_all]
  intro v
  exact ((continuous_apply v).continuousAt.comp hf).eventually
    (lt_mem_nhds (hpos v))

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- A positive global maximum becomes a local maximum in any continuous
mass-one chart. No stationarity or local optimality is assumed. -/
theorem isLocalMax_jointPhi_comp (S : ScalarData Roots Kinds Modules)
    {I : Type s} [TopologicalSpace I] (f : I → Roots ⊕ Kinds → ℝ) (x : I)
    (hf : ContinuousAt f x) (hmass : ∀ z, ∑ a, f z a = 1)
    (hpos : ∀ a, 0 < f x a) (hmax : S.jointPhi (f x) = S.macroMaximum) :
    IsLocalMax (fun z => S.jointPhi (f z)) x := by
  change ∀ᶠ z in 𝓝 x, S.jointPhi (f z) ≤ S.jointPhi (f x)
  filter_upwards [eventually_positive_coordinates f x hf hpos] with z hz
  rw [hmax]
  exact S.jointPhi_le_macroMaximum (f z) ⟨fun a => (hz a).le, hmass z⟩

/-- All formal partial derivatives vanish when a rational polynomial
represents the actual macro score in a continuous mass-one chart. -/
theorem chart_pderiv_eq_zero (S : ScalarData Roots Kinds Modules)
    {I : Type s} [Fintype I] [DecidableEq I]
    (P : MvPolynomial I ℚ) (f : (I → ℝ) → Roots ⊕ Kinds → ℝ) (x : I → ℝ)
    (heval : ∀ z, MvPolynomial.aeval z P = S.jointPhi (f z))
    (hf : ContinuousAt f x) (hmass : ∀ z, ∑ a, f z a = 1)
    (hpos : ∀ a, 0 < f x a) (hmax : S.jointPhi (f x) = S.macroMaximum) (i : I) :
    MvPolynomial.aeval x (MvPolynomial.pderiv i P) = 0 := by
  apply PolynomialCalculus.pderiv_aeval_eq_zero_of_isLocalMax
  have hm := S.isLocalMax_jointPhi_comp f x hf hmass hpos hmax
  simpa only [heval] using hm

end ScalarData

end TuranUniversality.StructuralThree
