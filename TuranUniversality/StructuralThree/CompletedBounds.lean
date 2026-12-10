module

public import TuranUniversality.StructuralThree.CompletedReservoir
public import TuranUniversality.StructuralThree.AmbiguityThresholds
public import TuranUniversality.StructuralThree.PhysicalAveraging
public import TuranUniversality.StructuralThree.MacroWindow

@[expose] public section

/-! # Localization and root averaging for completed profiles

The completed score is bounded by the same proved macro cap as an actual
finite presentation. Thus its coordinate margins follow from numerical
catalogue conditions. At a maximum, actual root averaging forces block
constancy; no such conclusion is assumed.
-/

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators
open Weighted

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

omit [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem aggregate_nonneg (kind : Data → Kinds) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p) (A : Kinds) : 0 ≤ aggregate kind p A :=
  add_nonneg (mass_nonneg kind (core p) (fun _i => hp.1 _) A) (hp.1 _)

omit [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem core_le_aggregate (kind : Data → Kinds) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p) (i : Data) : core p i ≤ aggregate kind p (kind i) := by
  have h : core p i ≤ (typePartition kind).mass (core p) (kind i) :=
    Finset.single_le_sum (fun j _ => show 0 ≤ core p j from hp.1 _)
      ((mem_typePartition kind (kind i) i).mpr rfl)
  exact h.trans (le_add_of_nonneg_right (hp.1 _))

theorem score_le_cappedScore (P : SaturatedPresentation S Data Components) (o : Data)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (κ u ε : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u) (hε : u ≤ 1/6-ε) :
    score P o κ p ≤ S.cappedScore (root p) (aggregate P.kind p) 0 0 ε := by
  have hD := P.weightedDefect_nonneg (root p) (core p) (fun r => hp.1 _)
  have ha : 0 ≤ core p o := hp.1 _
  have hb : core p o ≤ typeMass (aggregate P.kind p) :=
    (core_le_aggregate P.kind p hp o).trans
      (Finset.single_le_sum (fun A _ => aggregate_nonneg P.kind p hp A) (Finset.mem_univ _))
  have hc : κ*(core p o)^3 ≤ (1/6-ε)*(typeMass (aggregate P.kind p))^3 :=
    mul_le_mul (hκ.trans hε) (pow_le_pow_left₀ ha hb 3) (pow_nonneg ha 3) (hu.trans hε)
  unfold score ScalarData.cappedScore ScalarData.cappedPhi
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, sub_zero]
  linarith

variable [Nonempty (Roots ⊕ Kinds)]

theorem positive_anchor_of_gain (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (hgain : S.macroMaximum < score P o κ p) : 0 < core p o := by
  have hm := S.jointPhi_le_macroMaximum (Sum.elim (root p) (aggregate P.kind p))
    (aggregate_probability P.kind p hp)
  change S.phi (root p) (aggregate P.kind p) ≤ S.macroMaximum at hm
  have hD := P.weightedDefect_nonneg (root p) (core p) (fun r => hp.1 _)
  have ha : 0 ≤ core p o := hp.1 _
  by_contra hnot
  have hz : core p o = 0 := le_antisymm (le_of_not_gt hnot) ha
  unfold score at hgain
  rw [hz] at hgain
  norm_num at hgain
  linarith

theorem strict_margins_of_gain (P : SaturatedPresentation S Data Components) (o : Data)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (κ u ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1/6-ε)
    (hroot : 256*(64*S.localizationBudget L ε+2*(S.localizationRadius L ε)^2) <
      (Fintype.card Roots : ℝ))
    (htype : 256*(64*S.localizationBudget L ε+
      4*S.localizationBudget L ε/(Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ))
    (hgain : S.macroMaximum < score P o κ p) :
    (∀ r, 15/(16*(Fintype.card Roots : ℝ)) < root p r ∧
      root p r < 17/(16*(Fintype.card Roots : ℝ))) ∧
    ∀ A, 7/(16*(Fintype.card Roots : ℝ)) < aggregate P.kind p A ∧
      aggregate P.kind p A < 9/(16*(Fintype.card Roots : ℝ)) := by
  have hm : rootMass (root p)+(typeMass (aggregate P.kind p)+0) = 1 := by
    rw [add_zero, total_mass]
    exact hp.2
  exact S.pointwise_strict_margins_near_maximum (root p) (aggregate P.kind p)
    0 0 ε (score P o κ p) L h.kinds_pos (fun r => hp.1 _)
    (aggregate_nonneg P.kind p hp) (by norm_num) (by norm_num) hm
    h.epsilon_pos h.epsilon_mass h.module_bound h.reference_size
    h.localization_size h.quartic_size (score_le_cappedScore P o p hp κ u ε hu hκ huε)
    ((sub_le_self _ (by positivity)).trans hgain.le) hroot htype

omit [Nonempty (Roots ⊕ Kinds)] in
theorem blockConstant_of_maximizer (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : ∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p) :
    S.BlockConstant (root p) := by
  by_contra hnot
  let q : Coord Roots Data Kinds → ℝ :=
    Sum.elim (S.averageRoots (root p)) (Sum.elim (core p) (reservoir p))
  have hy : aggregate P.kind q = aggregate P.kind p := rfl
  have hprob : ProbabilityWeights q := by
    constructor
    · intro i
      cases i with
      | inl r => exact S.averageRoots_nonneg (root p) (fun s => hp.1 _) r
      | inr i =>
        cases i with
        | inl i => exact hp.1 _
        | inr A => exact hp.1 _
    · rw [← total_mass P.kind q, hy]
      change rootMass (S.averageRoots (root p))+typeMass (aggregate P.kind p) = 1
      rw [S.rootMass_averageRoots, total_mass]
      exact hp.2
  have hφ := S.phi_lt_averageRoots (root p) (aggregate P.kind p)
    (fun r => hp.1 _) (aggregate_nonneg P.kind p hp) hblocks hnot
  have hm := hmax q hprob
  unfold score at hm
  change S.phi (S.averageRoots (root p)) (aggregate P.kind p)-
    P.weightedDefect (S.averageRoots (root p)) (core p)+κ*(core p o)^3 ≤ _ at hm
  rw [P.weightedDefect_averageRoots] at hm
  linarith

end TuranUniversality.StructuralThree.CompletedProfile
