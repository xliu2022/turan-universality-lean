module

public import TuranUniversality.StructuralThree.StructuralDecoratedCylinder
public import TuranUniversality.StructuralThree.AmbiguityThresholds

@[expose] public section

/-! # Fixed numerical thresholds localize every actual positive score

The mass and root-block margins needed for cylinder extraction are proved
from the actual fully declared graph score. The only extra conditions are
fixed inequalities on the finite code/module parameters. We use the sharper
type-coordinate window to take `v = m/q`; using the coarse localization
radius in the energy gate would create an unnecessary dependence on block
length.
-/

namespace TuranUniversality.StructuralThree.StructuralScoreLocalization

open scoped BigOperators
open Weighted StructuralPhysicalTypes RootedGraphSplit DecodedMatchingExtraction
  StructuralActualScore

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind State terminal) Module)

/-- Numerical conditions on the fixed outer catalogue, with no graph,
score, deletion, cylinder, or machine conclusion among their fields. -/
structure Thresholds (ε u : ℝ) (L ℓ : ℕ) : Prop where
  ambiguity : AmbiguityThresholds S ε L
  root_size : 256 * (64 * S.localizationBudget L ε +
    2 * (S.localizationRadius L ε)^2) < (Fintype.card Roots : ℝ)
  type_size : 256 * (64 * S.localizationBudget L ε +
    4 * S.localizationBudget L ε / (Fintype.card (Kind State terminal) : ℝ)) <
      (Fintype.card Roots : ℝ)
  block_lower : ∀ e, ℓ ≤ (S.moduleRoots e).card
  core_reserve : 512*u*(Fintype.card (Kind State terminal) : ℝ) < (ℓ : ℝ)

variable {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
  (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free
    (StructuralLocalCompiler.rootedFamily terminal initial seed P (codePairs S.codes) S.rootBlock) G)
  (hcover : Covered (outer G) Finset.univ)
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs S.codes) (outer G) a = {kind a})

include hmodules houter hG hcover hdecl in
/-- The localization cap is proved for the literal decorated score, using
the actual graph bounds and its actual single protected coordinate. -/
theorem score_le_cappedScore (z : Roots → ℝ) (x : Data → ℝ) (κ u ε : ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1/6-ε) :
    StructuralDecoratedCylinder.score G z x κ p ≤
      S.cappedScore z ((typePartition kind).mass x) 0 0 ε := by
  have ho := StructuralDecoratedCylinder.outer_score_le_macro terminal initial seed P
    (codePairs S.codes) S.rootBlock G houter hG hcover kind hdecl z x hz hx
  rw [macro_eq_phi terminal initial seed S hmodules] at ho
  have hsum : 0 ≤ ∑ a, x a := Finset.sum_nonneg fun a _ => hx a
  have hp : x p ≤ ∑ a, x a := Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)
  have hr : κ*(x p)^3 ≤ (1/6-ε)*(∑ a, x a)^3 :=
    mul_le_mul (hκ.trans huε) (pow_le_pow_left₀ (hx p) hp 3) (pow_nonneg (hx p) 3)
      (hu.trans huε)
  unfold StructuralDecoratedCylinder.score ScalarData.cappedScore ScalarData.cappedPhi
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, sub_zero, typeMass_mass]
  exact add_le_add ho hr

variable [Nonempty (Roots ⊕ Kind State terminal)]

include hmodules houter hG hcover hdecl in
/-- All three graph-dependent numerical inputs of cylinder extraction are
consequences of fixed catalogue thresholds and positive actual score. -/
theorem localized_of_positive_score (ε u : ℝ) (L ℓ : ℕ)
    (h : Thresholds terminal S ε u L ℓ)
    (z : Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (p : Data)
    (hprob : ProbabilityWeights (Sum.elim z x))
    (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1/6-ε)
    (hgain : S.macroMaximum < StructuralDecoratedCylinder.score G z x κ p) :
    (∑ a, x a) ≤ (Fintype.card (Kind State terminal) : ℝ)/(Fintype.card Roots : ℝ) ∧
      (∀ e, 2*((ℓ : ℝ)/(4*(Fintype.card Roots : ℝ))) ≤ blockMass S.rootBlock z e) ∧
      128*u*((Fintype.card (Kind State terminal) : ℝ)/(Fintype.card Roots : ℝ)) <
        (ℓ : ℝ)/(4*(Fintype.card Roots : ℝ)) := by
  have hz : ∀ r, 0 ≤ z r := fun r => hprob.1 (Sum.inl r)
  have hx : ∀ a, 0 ≤ x a := fun a => hprob.1 (Sum.inr a)
  have hm : rootMass z + (typeMass ((typePartition kind).mass x) + 0) = 1 := by
    rw [typeMass_mass, add_zero]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rootMass] using hprob.2
  have hcap := score_le_cappedScore terminal initial seed S P hmodules G houter hG hcover kind hdecl
    z x κ u ε p hz hx hu hκ huε
  have hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ p :=
    (sub_le_self _ (by positivity)).trans hgain.le
  have hmargin := S.pointwise_strict_margins_near_maximum z ((typePartition kind).mass x)
    0 0 ε (StructuralDecoratedCylinder.score G z x κ p) L h.ambiguity.kinds_pos
    hz (mass_nonneg kind x hx) (by norm_num) (by norm_num) hm h.ambiguity.epsilon_pos
    h.ambiguity.epsilon_mass h.ambiguity.module_bound h.ambiguity.reference_size
    h.ambiguity.localization_size h.ambiguity.quartic_size hcap hnear h.root_size h.type_size
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.ambiguity.roots_pos
  have htype (A : Kind State terminal) : (typePartition kind).mass x A ≤
      1/(Fintype.card Roots : ℝ) := by
    apply (hmargin.2 A).2.le.trans
    apply (div_le_div_iff₀ (by positivity) hq).mpr
    nlinarith
  have hroot (r : Roots) : 1/(2*(Fintype.card Roots : ℝ)) ≤ z r := by
    apply le_trans _ (hmargin.1 r).1.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∑ a, x a) = typeMass ((typePartition kind).mass x) := (typeMass_mass kind x).symm
      _ ≤ ∑ _ : Kind State terminal, 1/(Fintype.card Roots : ℝ) :=
        Finset.sum_le_sum fun A _ => htype A
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  · intro e
    have hcard : (ℓ:ℝ) ≤ (S.moduleRoots e).card := by exact_mod_cast h.block_lower e
    have hsum : ((S.moduleRoots e).card : ℝ) * (1/(2*(Fintype.card Roots : ℝ))) ≤
        blockMass S.rootBlock z e := by
      calc
        _ = ∑ _ ∈ S.moduleRoots e, 1/(2*(Fintype.card Roots : ℝ)) := by simp
        _ ≤ ∑ r ∈ S.moduleRoots e, z r := Finset.sum_le_sum fun r _ => hroot r
        _ = _ := rfl
    calc
      2*((ℓ:ℝ)/(4*(Fintype.card Roots : ℝ))) = (ℓ:ℝ)*(1/(2*(Fintype.card Roots : ℝ))) := by ring
      _ ≤ ((S.moduleRoots e).card : ℝ)*(1/(2*(Fintype.card Roots : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ _ := hsum
  · apply (lt_div_iff₀ (by positivity : 0 < 4*(Fintype.card Roots : ℝ))).mpr
    calc
      128*u*((Fintype.card (Kind State terminal):ℝ)/(Fintype.card Roots:ℝ)) *
          (4*(Fintype.card Roots:ℝ)) = 512*u*(Fintype.card (Kind State terminal):ℝ) := by
        field_simp
        ring
      _ < _ := h.core_reserve

end TuranUniversality.StructuralThree.StructuralScoreLocalization
