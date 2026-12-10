module

public import TuranUniversality.StructuralThree.MacroPolarization

@[expose] public section

/-! # Macro symmetry under equal-domain block permutations

Only the block-constant macro polynomial is claimed to be symmetric. The
actual rigid root-code graphs need not admit any corresponding automorphism.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
variable (S : ScalarData Roots Kinds Modules) (ρ : Roots ≃ Roots) (σ : Modules ≃ Modules)
  (hb : ∀ r, S.rootBlock (ρ r) = Option.map σ (S.rootBlock r))

omit [Fintype Kinds] [Fintype Modules] in
include hb in
theorem moduleWeight_reindex (z : Roots → ℝ) (e : Modules) :
    S.moduleWeight (z ∘ ρ) e = S.moduleWeight z (σ e) := by
  have he (r : Roots) : S.rootBlock (ρ r) = some (σ e) ↔ S.rootBlock r = some e := by
    rw [hb]
    cases h : S.rootBlock r <;> simp [σ.injective.eq_iff]
  have hh := Equiv.sum_comp ρ (fun r => if S.rootBlock r = some (σ e) then z r else 0)
  simpa only [moduleWeight, moduleRoots, Finset.sum_filter, he,
    Function.comp_apply] using hh

omit [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] in
include hb in
theorem blockConstant_reindex (z : Roots → ℝ) (hz : S.BlockConstant z) :
    S.BlockConstant (z ∘ ρ) := by
  intro r s hrs
  apply hz
  rw [hb, hb, hrs]

omit [Fintype Kinds] in
include hb in
theorem correction_reindex (z : Roots → ℝ) (y : Kinds → ℝ)
    (hm : ∀ e, S.modules (σ e) = S.modules e) :
    S.correction (z ∘ ρ) y = S.correction z y := by
  unfold correction
  simp_rw [S.moduleWeight_reindex ρ σ hb]
  have hh := Equiv.sum_comp σ (fun e => S.moduleWeight z e * (S.modules e).correction y)
  simpa only [hm] using hh

include hb in
theorem phi_reindex (z : Roots → ℝ) (y : Kinds → ℝ)
    (hz : S.BlockConstant z) (hp : rootMass z + typeMass y = 1)
    (hm : ∀ e, S.modules (σ e) = S.modules e) :
    S.phi (z ∘ ρ) y = S.phi z y := by
  have hmass : rootMass (z ∘ ρ) = rootMass z := Equiv.sum_comp ρ z
  rw [S.phi_eq_base_add_correction _ _ (S.blockConstant_reindex ρ σ hb z hz)
      (by rw [hmass]; exact hp), S.phi_eq_base_add_correction z y hz hp,
    S.correction_reindex ρ σ hb z y hm]
  congr 1
  unfold MacroPolarization.basePolynomial
  have h₂ := Equiv.sum_comp ρ (fun r => (z r)^2)
  have h₃ := Equiv.sum_comp ρ (fun r => (z r)^3)
  simp only [Function.comp_apply, h₂, h₃]

end TuranUniversality.StructuralThree.ScalarData
