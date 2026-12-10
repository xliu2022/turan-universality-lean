module

public import TuranUniversality.StructuralThree.CompletedUniqueness
public import TuranUniversality.StructuralThree.StructuralBlockParameters

@[expose] public section

/-! # A unique completed optimizer under the fixed catalogue thresholds

All endpoint localization and smallness bounds are deduced from the
previously constructed numerical conditions. The remaining geometric
inputs refer to the actual core's zero-defect vector and signed energy.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted StructuralPhysicalTypes

noncomputable def completedGamma (q L : ℕ) : ℝ := (L:ℝ)/(4*(q:ℝ))
noncomputable def completedEnergyCap (q L : ℕ) (u : ℝ) : ℝ :=
  (u/(q:ℝ)^3)/completedGamma q L

universe u v a b
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind State terminal) Module)

theorem midpoint_numerical_bounds (ε u : ℝ) (L : ℕ)
    (h : StructuralBlockParameters.Conditions terminal S ε u L)
    (hu : 0 < u) (huε : u ≤ 1/6-ε) :
    0 < completedGamma (Fintype.card Roots) L ∧
    16*(L:ℝ)*completedEnergyCap (Fintype.card Roots) L u ≤
      completedGamma (Fintype.card Roots) L ∧
    3*u/(2*(Fintype.card Roots : ℝ)*(1/6:ℝ)^2) ≤ 1/64 ∧
    3*u*32/(2*(Fintype.card Roots : ℝ)) ≤ completedGamma (Fintype.card Roots) L/16 := by
  let q : ℝ := Fintype.card Roots
  let m : ℝ := Fintype.card (Kind State terminal)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast h.score.ambiguity.roots_pos
  have hm : 12 ≤ m := h.score.ambiguity.kinds_ge_twelve
  have hu1 : u ≤ 1 := by have he := h.score.ambiguity.epsilon_pos; linarith
  have hq3456 : 3456 ≤ q := by
    have he := h.score.ambiguity.epsilon_le
    have hs := h.score.ambiguity.localization_size
    have ht := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith only [he]) hq.le
    change 3456 ≤ ε*q at hs
    linarith only [hs, ht]
  have hcore := h.score.core_reserve
  change 512*u*m < (L:ℝ) at hcore
  have hLm : 6144*u ≤ 512*u*m := by
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 512*u by positivity)
    nlinarith only [hm']
  have hL : 0 < (L:ℝ) := by nlinarith only [hcore, hLm, hu]
  have hL3072 : 3072*u ≤ (L:ℝ) := by nlinarith only [hcore, hLm, hu]
  have hL256 : 256*u ≤ (L:ℝ) := by nlinarith only [hL3072, hu]
  have hLq : (L:ℝ) ≤ (L:ℝ)*q := by
    have ht := mul_le_mul_of_nonneg_left (show 1 ≤ q by linarith only [hq3456]) hL.le
    simpa only [mul_one] using ht
  have hγ : 0 < completedGamma (Fintype.card Roots) L := div_pos hL (by positivity)
  refine ⟨hγ, ?_, ?_, ?_⟩
  · have hid : 16*(L:ℝ)*completedEnergyCap (Fintype.card Roots) L u = 64*u/q^2 := by
      unfold completedEnergyCap completedGamma
      change 16*(L:ℝ)*((u/q^3)/((L:ℝ)/(4*q))) = _
      field_simp
      ring
    rw [hid]
    change 64*u/q^2 ≤ (L:ℝ)/(4*q)
    apply (div_le_div_iff₀ (pow_pos hq 2) (by positivity : 0 < 4*q)).mpr
    have ht := mul_le_mul_of_nonneg_right (hL256.trans hLq) hq.le
    nlinarith only [ht]
  · change 3*u/(2*q*(1/6:ℝ)^2) ≤ 1/64
    have hid : 3*u/(2*q*(1/6:ℝ)^2) = 54*u/q := by field_simp; ring
    rw [hid]
    apply (div_le_iff₀ hq).mpr
    nlinarith only [hu1, hq3456]
  · change 3*u*32/(2*q) ≤ ((L:ℝ)/(4*q))/16
    apply (mul_le_mul_iff_of_pos_right hq).mp
    have hleft : (3*u*32/(2*q))*q = 48*u := by field_simp; ring
    have hright : (((L:ℝ)/(4*q))/16)*q = (L:ℝ)/64 := by field_simp; ring
    rw [hleft, hright]
    linarith only [hL3072]

variable {Data : Type a} {Components : Type b}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Nonempty (Roots ⊕ Kind State terminal)]

theorem exists_unique_structural_maximizer (ε u : ℝ) (L : ℕ)
    (h : StructuralBlockParameters.Conditions terminal S ε u L)
    (hu : 0 < u) (huε : u ≤ 1/6-ε)
    (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ) (hφ : ∀ i, (1/6:ℝ) ≤ φ i) (ho : φ o = 1)
    (hzero : ∀ e, (P.relation e).defect φ = 0)
    (hosc : ∀ d : Data → ℝ, ∀ i, (d i/φ i-d o)^2 ≤ 32*totalDefect P d)
    (κ : ℝ) (hκ : 0 < κ) (hκu : κ ≤ u) :
    ∃! p : Coord Roots Data (Kind State terminal) → ℝ, ProbabilityWeights p ∧
      ∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p := by
  let γ := completedGamma (Fintype.card Roots) L
  let K := completedEnergyCap (Fintype.card Roots) L u
  obtain ⟨hγ, hcross, hsmallY, hsmallD⟩ := midpoint_numerical_bounds terminal S ε u L h hu huε
  change 0 < γ at hγ
  obtain ⟨w, ⟨hw, hwmax, hwpos, _⟩, _⟩ :=
    h.unique_positive_maximizer terminal S ε u L
  obtain ⟨v, hv, hvgain⟩ := exists_score_gt_macro P o φ
    (fun i => (by norm_num : (0:ℝ) ≤ 1/6).trans (hφ i)) ho hzero w hw
    (fun A => hwpos (Sum.inr A)) κ hκ
  rw [hwmax] at hvgain
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.score.ambiguity.roots_pos
  have hlocal (p : Coord Roots Data (Kind State terminal) → ℝ) (hp : ProbabilityWeights p)
      (hmax : ∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p) :
      MacroWindow.InBox (Fintype.card Roots : ℝ) (root p) (aggregate P.kind p) ∧
      core p o ≤ 1/(Fintype.card Roots : ℝ) ∧
      (∀ e, 2*γ ≤ S.moduleWeight (root p) e) ∧ totalDefect P (core p) ≤ K := by
    have hgain : S.macroMaximum < score P o κ p := hvgain.trans_le (hmax v hv)
    have hm := strict_margins_of_gain P o p hp κ u ε L h.score.ambiguity
      hu.le hκu huε h.score.root_size h.score.type_size hgain
    have hb := MacroWindow.of_strict_margins (Fintype.card Roots : ℝ)
      (root p) (aggregate P.kind p) hq hm.1 hm.2
    have ha : core p o ≤ 1/(Fintype.card Roots : ℝ) :=
      (core_le_aggregate P.kind p hp o).trans (hb.2 (P.kind o)).2
    have hr (r : Roots) : 1/(2*(Fintype.card Roots : ℝ)) ≤ root p r := by
      apply le_trans _ (hm.1 r).1.le
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [hq]
    have hz (e : Module) : 2*γ ≤ S.moduleWeight (root p) e := by
      have hc : (L:ℝ) ≤ (S.moduleRoots e).card := by exact_mod_cast h.score.block_lower e
      have hs := Finset.sum_le_sum (s := S.moduleRoots e) (fun r _ => hr r)
      simp only [Finset.sum_const, nsmul_eq_mul] at hs
      change ((S.moduleRoots e).card : ℝ)*(1/(2*(Fintype.card Roots : ℝ))) ≤
        S.moduleWeight (root p) e at hs
      have ht := mul_le_mul_of_nonneg_right hc
        (show 0 ≤ 1/(2*(Fintype.card Roots : ℝ)) by positivity)
      calc
        2*γ = (L:ℝ)*(1/(2*(Fintype.card Roots : ℝ))) := by
          dsimp [γ, completedGamma]
          ring
        _ ≤ _ := ht.trans hs
    exact ⟨hb, ha, hz, (totalDefect_lt_of_gain P o p hp κ u
      (Fintype.card Roots : ℝ) γ hu.le hq hγ hκu ha hz hgain).le⟩
  obtain ⟨p, hp, hmaxp⟩ := exists_maximizer P o κ
  refine ⟨p, ⟨hp, hmaxp⟩, ?_⟩
  intro q hq'
  obtain ⟨hbp, hap, hZp, hDp⟩ := hlocal p hp hmaxp
  obtain ⟨hbq, haq, hZq, hDq⟩ := hlocal q hq'.1 hq'.2
  exact (maximizers_eq_of_local_bounds P o φ (1/6) 32 (by norm_num) (by norm_num)
    hφ ho hzero hosc κ u γ K L hκ hκu hγ h.score.ambiguity.roots_pos
    h.score.ambiguity.module_bound h.blocks h.curvature_base h.curvature_modules
    hcross hsmallY hsmallD p q hp hq'.1 hmaxp hq'.2 hbp hbq hap haq hZp hZq hDp hDq).symm

end TuranUniversality.StructuralThree.CompletedProfile
