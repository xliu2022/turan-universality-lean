module

public import TuranUniversality.StructuralThree.CompletedProfile
public import TuranUniversality.StructuralThree.PhysicalPolarization
public import TuranUniversality.StructuralThree.MacroUniqueness

@[expose] public section

/-! # Exact MacroPolarization.midpoint identity for the actual completed score

All root weights, core weights and reservoir masses remain actual coordinates.
The cross term is the polarization of the actual matching/star defects.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted PhysicalPolarization MacroPolarization

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem aggregate_midpoint (kind : Data → Kinds) (p q : Coord Roots Data Kinds → ℝ) :
    aggregate kind (MacroPolarization.midpoint p q) = MacroPolarization.midpoint (aggregate kind p) (aggregate kind q) := by
  funext A
  simp only [aggregate, TypePartition.mass, core, reservoir, MacroPolarization.midpoint,
    ← Finset.sum_div, Finset.sum_add_distrib]
  ring

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem aggregate_direction (kind : Data → Kinds) (p q : Coord Roots Data Kinds → ℝ) :
    aggregate kind (direction p q) = direction (aggregate kind p) (aggregate kind q) := by
  funext A
  simp only [aggregate, TypePartition.mass, core, reservoir, direction,
    Finset.sum_sub_distrib]
  ring

omit [Fintype Kinds] [Fintype Modules] [Fintype Data] [DecidableEq Data] [Fintype Components] in
theorem moduleWeight_midpoint (z z' : Roots → ℝ) (e : Modules) :
    S.moduleWeight (MacroPolarization.midpoint z z') e = (S.moduleWeight z e+S.moduleWeight z' e)/2 := by
  simp only [ScalarData.moduleWeight, MacroPolarization.midpoint, ← Finset.sum_div, Finset.sum_add_distrib]

omit [Fintype Kinds] [Fintype Modules] [Fintype Data] [DecidableEq Data] [Fintype Components] in
theorem moduleWeight_direction (z z' : Roots → ℝ) (e : Modules) :
    S.moduleWeight (direction z z') e = S.moduleWeight z' e-S.moduleWeight z e := by
  simp only [ScalarData.moduleWeight, direction, Finset.sum_sub_distrib]

theorem weightedDefect_midpoint (P : SaturatedPresentation S Data Components)
    (z z' : Roots → ℝ) (x x' : Data → ℝ) :
    P.weightedDefect (MacroPolarization.midpoint z z') (MacroPolarization.midpoint x x') =
      (P.weightedDefect z x+P.weightedDefect z' x')/2 -
      (∑ e, S.moduleWeight (MacroPolarization.midpoint z z') e*(P.relation e).defect (direction x x'))/8 -
      (∑ e, S.moduleWeight (direction z z') e*
        polar (P.relation e) (MacroPolarization.midpoint x x') (direction x x'))/4 := by
  have h (e : Modules) :
      S.moduleWeight (MacroPolarization.midpoint z z') e*(P.relation e).defect (MacroPolarization.midpoint x x') =
      (S.moduleWeight z e*(P.relation e).defect x+
        S.moduleWeight z' e*(P.relation e).defect x')/2 -
      S.moduleWeight (MacroPolarization.midpoint z z') e*(P.relation e).defect (direction x x')/4 -
      S.moduleWeight (direction z z') e*
        polar (P.relation e) (MacroPolarization.midpoint x x') (direction x x')/2 := by
    rw [moduleWeight_midpoint, moduleWeight_direction,
      defect_midpoint, polar_midpoint_direction]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun e _ => h e)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hs
  unfold SaturatedPresentation.weightedDefect
  linarith only [hs]

/-- The exact physical MacroPolarization.midpoint identity, without localization assumptions. -/
theorem score_midpoint (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p q : Coord Roots Data Kinds → ℝ) :
    score P o κ (MacroPolarization.midpoint p q)-(score P o κ p+score P o κ q)/2 =
      S.phi (MacroPolarization.midpoint (root p) (root q)) (MacroPolarization.midpoint (aggregate P.kind p) (aggregate P.kind q)) -
        (S.phi (root p) (aggregate P.kind p)+S.phi (root q) (aggregate P.kind q))/2 +
      (∑ e, S.moduleWeight (MacroPolarization.midpoint (root p) (root q)) e*
        (P.relation e).defect (direction (core p) (core q)))/8 +
      (∑ e, S.moduleWeight (direction (root p) (root q)) e*
        polar (P.relation e) (MacroPolarization.midpoint (core p) (core q)) (direction (core p) (core q)))/4 -
      3*κ*MacroPolarization.midpoint (core p) (core q) o*(direction (core p) (core q) o)^2/4 := by
  unfold score
  rw [aggregate_midpoint]
  change S.phi (MacroPolarization.midpoint (root p) (root q)) _ -
      P.weightedDefect (MacroPolarization.midpoint (root p) (root q)) (MacroPolarization.midpoint (core p) (core q)) +
      κ*(MacroPolarization.midpoint (core p) (core q) o)^3 - _ = _
  rw [weightedDefect_midpoint]
  simp only [MacroPolarization.midpoint, direction]
  ring

end TuranUniversality.StructuralThree.CompletedProfile
