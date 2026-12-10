module

public import TuranUniversality.StructuralThree.CompletedEnergyBounds

@[expose] public section

/-! # Uniqueness on an actual finite completed simplex

The proof uses the actual defect polarization, actual active reservoirs,
the proved macro curvature, and an explicit signed oscillation estimate
for the supplied core. The separate geometric construction must establish
that estimate before this theorem is applied to a machine core.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted PhysicalPolarization

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem maximizers_eq_of_local_bounds
    (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hφ : ∀ i, c ≤ φ i) (ho : φ o = 1) (hzero : ∀ e, (P.relation e).defect φ = 0)
    (hosc : ∀ h : Data → ℝ, ∀ i, (h i/φ i-h o)^2 ≤ C*totalDefect P h)
    (κ u γ K : ℝ) (L : ℕ) (hκ : 0 < κ) (hκu : κ ≤ u) (hγ : 0 < γ)
    (hq : 0 < Fintype.card Roots)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hbase : 64*(Fintype.card Kinds : ℝ)+16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4*(Fintype.card Modules : ℝ)*((Fintype.card Kinds : ℝ)+1)*
      (5*L+(Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ))
    (hsmallCross : 16*(L:ℝ)*K ≤ γ)
    (hsmallY : 3*u/(2*(Fintype.card Roots : ℝ)*c^2) ≤ 1/64)
    (hsmallD : 3*u*C/(2*(Fintype.card Roots : ℝ)) ≤ γ/16)
    (p q : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p) (hqprob : ProbabilityWeights q)
    (hmaxp : ∀ t, ProbabilityWeights t → score P o κ t ≤ score P o κ p)
    (hmaxq : ∀ t, ProbabilityWeights t → score P o κ t ≤ score P o κ q)
    (hboxp : MacroWindow.InBox (Fintype.card Roots : ℝ) (root p) (aggregate P.kind p))
    (hboxq : MacroWindow.InBox (Fintype.card Roots : ℝ) (root q) (aggregate P.kind q))
    (hap : core p o ≤ 1/(Fintype.card Roots : ℝ))
    (haq : core q o ≤ 1/(Fintype.card Roots : ℝ))
    (hZp : ∀ e, 2*γ ≤ S.moduleWeight (root p) e)
    (hZq : ∀ e, 2*γ ≤ S.moduleWeight (root q) e)
    (hDp : totalDefect P (core p) ≤ K) (hDq : totalDefect P (core q) ≤ K) : p = q := by
  let z := MacroPolarization.midpoint (root p) (root q)
  let x := MacroPolarization.midpoint (core p) (core q)
  let dz := MacroPolarization.direction (root p) (root q)
  let h := MacroPolarization.direction (core p) (core q)
  let dy := MacroPolarization.direction (aggregate P.kind p) (aggregate P.kind q)
  let Y2 : ℝ := ∑ A, (dy A)^2
  let Z2 : ℝ := ∑ r, (dz r)^2
  let N2 : ℝ := Y2+Z2
  let D : ℝ := totalDefect P h
  let U : ℝ := ∑ e, S.moduleWeight z e*(P.relation e).defect h
  let B : ℝ := ∑ e, S.moduleWeight dz e*polar (P.relation e) x h
  have hY : 0 ≤ Y2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN : 0 ≤ N2 := add_nonneg hY hZ
  have hD : 0 ≤ D := totalDefect_nonneg P h
  have hqR : (0:ℝ) < Fintype.card Roots := by exact_mod_cast hq
  have hu : 0 ≤ u := hκ.le.trans hκu
  have hpzero := exists_active_zero_reservoir P o φ (fun i => hc.le.trans (hφ i))
    ho hzero κ hκ p hp hmaxp
  have hqzero := exists_active_zero_reservoir P o φ (fun i => hc.le.trans (hφ i))
    ho hzero κ hκ q hqprob hmaxq
  have hanchor : (h o)^2 ≤ 2*Y2/c^2+2*C*D :=
    anchored_sq_bound P.kind o p q hp hqprob φ c C D hc hφ hC hD hpzero hqzero (hosc h)
  have hpblock := blockConstant_of_maximizer P o κ p hp hblocks hmaxp
  have hqblock := blockConstant_of_maximizer P o κ q hqprob hblocks hmaxq
  have hmassp : rootMass (root p)+typeMass (aggregate P.kind p) = 1 :=
    (total_mass P.kind p).trans hp.2
  have hmassq : rootMass (root q)+typeMass (aggregate P.kind q) = 1 :=
    (total_mass P.kind q).trans hqprob.2
  have hmacro := S.phi_midpoint_gain (root p) (root q) (aggregate P.kind p)
    (aggregate P.kind q) L hq hpblock hqblock hmassp hmassq hboxp hboxq hL hbase hcorr
  change (S.phi (root p) (aggregate P.kind p)+S.phi (root q) (aggregate P.kind q))/2+
    N2/16 ≤ S.phi z (MacroPolarization.midpoint (aggregate P.kind p) (aggregate P.kind q)) at hmacro
  have hxenergy : totalDefect P x ≤ K := by
    have ht := totalDefect_midpoint_le P (core p) (core q)
    change totalDefect P x ≤ _ at ht
    linarith only [ht, hDp, hDq]
  have hcross : |B|/4 ≤ N2/64+γ*D/16 :=
    midpoint_cross_bound P dz x h L K γ N2 hL hxenergy hγ.le hN
      (by change Z2 ≤ Y2+Z2; linarith only [hY]) hsmallCross
  have hZmid (e : Modules) : 2*γ ≤ S.moduleWeight z e := by
    change 2*γ ≤ S.moduleWeight (MacroPolarization.midpoint (root p) (root q)) e
    rw [moduleWeight_midpoint]
    linarith only [hZp e, hZq e]
  have henergy : γ*D/4 ≤ U/8 := by
    have he := weightedDefect_ge P z h γ hZmid
    change γ*D ≤ U/2 at he
    linarith only [he]
  have hamid : x o ≤ 1/(Fintype.card Roots : ℝ) := by
    change (core p o+core q o)/2 ≤ _
    linarith only [hap, haq]
  have hamid0 : 0 ≤ x o := by
    change 0 ≤ (core p o+core q o)/2
    exact div_nonneg (add_nonneg (hp.1 _) (hqprob.1 _)) (by norm_num)
  have hreward : 3*κ*x o*(h o)^2/4 ≤ N2/64+γ*D/16 :=
    cubic_midpoint_loss κ u (Fintype.card Roots : ℝ) c C γ (x o) (h o) Y2 N2 D
      hu hqR hc hκu hamid0 hamid hY (by dsimp [N2]; linarith only [hZ]) hD
      hanchor hsmallY hsmallD
  have hid := score_midpoint P o κ p q
  change score P o κ (MacroPolarization.midpoint p q)-(score P o κ p+score P o κ q)/2 =
    S.phi z (MacroPolarization.midpoint (aggregate P.kind p) (aggregate P.kind q))-
      (S.phi (root p) (aggregate P.kind p)+S.phi (root q) (aggregate P.kind q))/2+
      U/8+B/4-3*κ*x o*(h o)^2/4 at hid
  have hscore : score P o κ q = score P o κ p := le_antisymm (hmaxp q hqprob) (hmaxq p hp)
  have hm := hmaxp (MacroPolarization.midpoint p q) (MacroWindow.probability_midpoint p q hp hqprob)
  rw [hscore] at hid
  have hneg : -|B| ≤ B := neg_abs_le B
  have hfinal : N2/32+γ*D/8 ≤ 0 := by
    linarith only [hmacro, henergy, hcross, hreward, hid, hm, hneg]
  have hNzero : N2 = 0 := by nlinarith only [hfinal, hN, hD, hγ]
  have hDzero : D = 0 := by nlinarith only [hfinal, hN, hD, hγ]
  have hYzero : Y2 = 0 := by dsimp [N2] at hNzero; linarith only [hNzero, hY, hZ]
  have hazero : h o = 0 := by
    rw [hYzero, hDzero] at hanchor
    norm_num at hanchor
    exact hanchor
  obtain ⟨hroot, hagg⟩ :=
    (MacroWindow.direction_sq_add_eq_zero_iff (root p) (root q)
      (aggregate P.kind p) (aggregate P.kind q)).mp
        (by change Z2+Y2 = 0; dsimp [N2] at hNzero; linarith only [hNzero])
  have hcore : core p = core q := by
    funext i
    have hi := hosc h i
    change (h i/φ i-h o)^2 ≤ C*D at hi
    rw [hDzero, hazero, mul_zero, sub_zero] at hi
    have hdiv : h i/φ i = 0 := (sq_eq_zero_iff).mp (le_antisymm hi (sq_nonneg _))
    have hn : φ i ≠ 0 := ne_of_gt (hc.trans_le (hφ i))
    have hz := (div_eq_zero_iff).mp hdiv
    have hh : h i = 0 := hz.resolve_right hn
    exact (sub_eq_zero.mp hh).symm
  have hres : reservoir p = reservoir q := by
    funext A
    have ha := congrFun hagg A
    unfold aggregate at ha
    rw [hcore] at ha
    linarith only [ha]
  funext i
  cases i with
  | inl r => exact congrFun hroot r
  | inr i =>
    cases i with
    | inl i => exact congrFun hcore i
    | inr A => exact congrFun hres A

end TuranUniversality.StructuralThree.CompletedProfile
