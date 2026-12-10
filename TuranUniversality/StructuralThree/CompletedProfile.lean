module

public import TuranUniversality.StructuralThree.PhysicalHomogeneity
public import TuranUniversality.StructuralThree.MacroMaximum

@[expose] public section

/-! # The finite completed simplex for an actual physical core

Every original core coordinate is retained, and each type gets one
additional reservoir coordinate. The score uses the actual matching/star
defects of the supplied finite core. This module proves compact attainment
and the strict gain obtained by inserting a positive zero-defect core
into a positive macro optimizer. Legality of a particular machine core
and uniqueness of the resulting maximum are separate theorems.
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

abbrev Coord (Roots : Type u) (Data : Type a) (Kinds : Type v) := Roots ⊕ (Data ⊕ Kinds)

def root (p : Coord Roots Data Kinds → ℝ) (r : Roots) : ℝ := p (Sum.inl r)
def core (p : Coord Roots Data Kinds → ℝ) (i : Data) : ℝ := p (Sum.inr (Sum.inl i))
def reservoir (p : Coord Roots Data Kinds → ℝ) (A : Kinds) : ℝ := p (Sum.inr (Sum.inr A))

noncomputable def aggregate (kind : Data → Kinds) (p : Coord Roots Data Kinds → ℝ)
    (A : Kinds) : ℝ := (typePartition kind).mass (core p) A + reservoir p A

omit [DecidableEq Roots] in
theorem total_mass (kind : Data → Kinds) (p : Coord Roots Data Kinds → ℝ) :
    rootMass (root p) + typeMass (aggregate kind p) = ∑ i, p i := by
  unfold aggregate typeMass
  rw [Finset.sum_add_distrib]
  change rootMass (root p) + (typeMass ((typePartition kind).mass (core p)) + _) = _
  rw [typeMass_mass, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

omit [DecidableEq Roots] in
theorem aggregate_probability (kind : Data → Kinds) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p) :
    ProbabilityWeights (Sum.elim (root p) (aggregate kind p)) := by
  constructor
  · intro i
    cases i with
    | inl r => exact hp.1 _
    | inr A =>
      exact add_nonneg (mass_nonneg kind (core p) (fun d => hp.1 _) A) (hp.1 _)
  · rw [Fintype.sum_sum_type]
    exact (total_mass kind p).trans hp.2

noncomputable def score (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p : Coord Roots Data Kinds → ℝ) : ℝ :=
  S.phi (root p) (aggregate P.kind p) - P.weightedDefect (root p) (core p) + κ*(core p o)^3

omit [Fintype Modules] [DecidableEq Modules] in
theorem continuous_relationDefect (P : SaturatedPresentation S Data Components) (e : Modules) :
    Continuous (fun p : Coord Roots Data Kinds → ℝ => (P.relation e).defect (core p)) := by
  cases P.relation e with
  | matching D =>
    unfold ModuleRelation.defect PartialMatching.defect core
    fun_prop
  | time T =>
    unfold ModuleRelation.defect StarForest.defect TypePartition.mass core
    fun_prop

theorem continuous_score (P : SaturatedPresentation S Data Components) (o : Data) (κ : ℝ) :
    Continuous (score P o κ) := by
  have hc : Continuous (fun p : Coord Roots Data Kinds → ℝ =>
      P.weightedDefect (root p) (core p)) := by
    unfold SaturatedPresentation.weightedDefect
    apply Continuous.div_const
    apply continuous_finsetSum
    intro e _
    apply Continuous.mul
    · unfold ScalarData.moduleWeight root
      fun_prop
    · exact continuous_relationDefect P e
  have hm : Continuous (fun p : Coord Roots Data Kinds → ℝ =>
      S.phi (root p) (aggregate P.kind p)) := by
    unfold ScalarData.phi ScalarData.correction ScalarData.moduleWeight ModuleData.correction
      codeCoefficient rootMass elementary aggregate TypePartition.mass root core reservoir
    fun_prop
  exact (hm.sub hc).add (continuous_const.mul ((continuous_apply _).pow 3))

theorem score_mono_coefficient (P : SaturatedPresentation S Data Components) (o : Data)
    (κ ℓ : ℝ) (hκ : κ ≤ ℓ) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p) : score P o κ p ≤ score P o ℓ p := by
  unfold score
  have h := mul_le_mul_of_nonneg_right hκ (pow_nonneg (hp.1 (Sum.inr (Sum.inl o))) 3)
  change κ*(core p o)^3 ≤ ℓ*(core p o)^3 at h
  linarith

/-- The finite completed simplex has an actual maximum for every coefficient. -/
theorem exists_maximizer (P : SaturatedPresentation S Data Components) (o : Data) (κ : ℝ) :
    ∃ p : Coord Roots Data Kinds → ℝ, ProbabilityWeights p ∧
      ∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p := by
  let : Nonempty (Coord Roots Data Kinds) := ⟨Sum.inr (Sum.inl o)⟩
  obtain ⟨p, hp, hmax⟩ := probabilityWeights_isCompact.exists_isMaxOn
    probabilityWeights_nonempty (continuous_score P o κ).continuousOn
  exact ⟨p, hp, fun q hq => hmax hq⟩

/-- A positive finite family has a common positive lower bound. -/
theorem exists_positive_lower (f : Kinds → ℝ) (hf : ∀ A, 0 < f A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A, δ ≤ f A := by
  have h : ∀ I : Finset Kinds, ∃ δ : ℝ, 0 < δ ∧ ∀ A ∈ I, δ ≤ f A := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert A I hA ih =>
      obtain ⟨δ, hδ, hI⟩ := ih
      refine ⟨min (f A) δ, lt_min (hf A) hδ, ?_⟩
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hI B hB)
  obtain ⟨δ, hδ, h⟩ := h Finset.univ
  exact ⟨δ, hδ, fun A => h A (Finset.mem_univ A)⟩

/-- Insert a small multiple of the actual kernel vector. All reservoir
coordinates remain nonnegative, the macro coordinates are unchanged, and
the literal cubic reward gives strict gain. -/
theorem exists_score_gt_macro
    (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ) (hφ : ∀ i, 0 ≤ φ i) (ho : φ o = 1)
    (hzero : ∀ e, (P.relation e).defect φ = 0)
    (pstar : Roots ⊕ Kinds → ℝ) (hp : ProbabilityWeights pstar)
    (hpos : ∀ A, 0 < pstar (Sum.inr A)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ p : Coord Roots Data Kinds → ℝ, ProbabilityWeights p ∧
      S.jointPhi pstar < score P o κ p := by
  obtain ⟨δ, hδ, hδbound⟩ := exists_positive_lower (fun A => pstar (Sum.inr A)) hpos
  let T : ℝ := ∑ i, φ i
  have hT : 0 < T := by
    have h := Finset.single_le_sum (fun i _ => hφ i) (Finset.mem_univ o)
    rw [ho] at h
    change 1 ≤ T at h
    linarith
  let a : ℝ := δ/T
  have ha : 0 < a := div_pos hδ hT
  let x : Data → ℝ := fun i => a*φ i
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg ha.le (hφ i)
  have htype : ∀ A, (typePartition P.kind).mass x A ≤ pstar (Sum.inr A) := by
    intro A
    have hsum : (typePartition P.kind).mass x A ≤ ∑ i, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)
    have hm : (∑ i, x i) = δ := by
      simp only [x, ← Finset.mul_sum]
      change (δ/T)*T = δ
      field_simp
    exact (hsum.trans_eq hm).trans (hδbound A)
  let r : Kinds → ℝ := fun A => pstar (Sum.inr A) - (typePartition P.kind).mass x A
  let p : Coord Roots Data Kinds → ℝ := Sum.elim (fun i => pstar (Sum.inl i)) (Sum.elim x r)
  have hy : aggregate P.kind p = fun A => pstar (Sum.inr A) := by
    funext A
    change (typePartition P.kind).mass x A + (pstar (Sum.inr A) - (typePartition P.kind).mass x A) = _
    ring
  have hprob : ProbabilityWeights p := by
    constructor
    · intro i
      cases i with
      | inl i => exact hp.1 _
      | inr i =>
        cases i with
        | inl i => exact hx i
        | inr A => exact sub_nonneg.mpr (htype A)
    · rw [← total_mass P.kind p, hy]
      simpa only [rootMass, typeMass, Fintype.sum_sum_type, root, p, Sum.elim_inl] using hp.2
  have hD : P.weightedDefect (root p) (core p) = 0 := by
    unfold SaturatedPresentation.weightedDefect
    have hd : ∀ e, (P.relation e).defect (core p) = 0 := by
      intro e
      change (P.relation e).defect (fun i => a*φ i) = 0
      rw [PhysicalHomogeneity.relationDefect_scale, hzero e, mul_zero]
    simp [hd]
  have hxroot : core p o = a := by change a*φ o = a; rw [ho, mul_one]
  refine ⟨p, hprob, ?_⟩
  unfold score
  rw [hy, hD, hxroot, sub_zero]
  exact lt_add_of_pos_right _ (mul_pos hκ (pow_pos ha 3))

end TuranUniversality.StructuralThree.CompletedProfile
