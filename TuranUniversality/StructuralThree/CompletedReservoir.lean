module

public import TuranUniversality.StructuralThree.CompletedMidpoint

@[expose] public section

/-! # An actual maximizing completed profile exhausts an active reservoir

Shifting the physical core along its genuine zero-defect vector preserves
the macro coordinates and every defect. Strict cubic gain therefore forces
at least one active reservoir to have zero mass at any maximum.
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

noncomputable def kernelShift (kind : Data → Kinds)
    (p : Coord Roots Data Kinds → ℝ) (φ : Data → ℝ) (t : ℝ) : Coord Roots Data Kinds → ℝ :=
  Sum.elim (root p) (Sum.elim (fun i => core p i+t*φ i)
    (fun A => reservoir p A-t*(typePartition kind).mass φ A))

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem aggregate_kernelShift (kind : Data → Kinds)
    (p : Coord Roots Data Kinds → ℝ) (φ : Data → ℝ) (t : ℝ) :
    aggregate kind (kernelShift kind p φ t) = aggregate kind p := by
  funext A
  simp only [aggregate, TypePartition.mass, kernelShift, core, reservoir,
    Sum.elim_inr, Sum.elim_inl, Finset.sum_add_distrib, Finset.mul_sum]
  ring

omit [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] in
theorem probability_kernelShift (kind : Data → Kinds)
    (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (φ : Data → ℝ) (hφ : ∀ i, 0 ≤ φ i) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ A, t*(typePartition kind).mass φ A ≤ reservoir p A) :
    ProbabilityWeights (kernelShift kind p φ t) := by
  constructor
  · intro i
    cases i with
    | inl r => exact hp.1 _
    | inr i =>
      cases i with
      | inl i => exact add_nonneg (hp.1 _) (mul_nonneg ht (hφ i))
      | inr A => exact sub_nonneg.mpr (hr A)
  · rw [← total_mass kind, aggregate_kernelShift]
    change rootMass (root p)+typeMass (aggregate kind p) = 1
    rw [total_mass]
    exact hp.2

theorem score_kernelShift (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p : Coord Roots Data Kinds → ℝ) (φ : Data → ℝ)
    (hφ : ∀ e, (P.relation e).defect φ = 0) (ho : φ o = 1) (t : ℝ) :
    score P o κ (kernelShift P.kind p φ t) =
      score P o κ p+κ*((core p o+t)^3-(core p o)^3) := by
  have hd : P.weightedDefect (root p) (core (kernelShift P.kind p φ t)) =
      P.weightedDefect (root p) (core p) := by
    unfold SaturatedPresentation.weightedDefect
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    change _*(P.relation e).defect (fun i => core p i+t*φ i) = _
    rw [defect_kernel_shift _ _ _ (hφ e)]
  unfold score
  rw [aggregate_kernelShift]
  change S.phi (root p) (aggregate P.kind p)-
    P.weightedDefect (root p) (core (kernelShift P.kind p φ t))+
      κ*(core p o+t*φ o)^3 = _
  rw [hd, ho]
  ring

/-- An active type has strictly positive kernel mass. At an actual maximum,
one such type must have an exhausted reservoir. -/
theorem exists_active_zero_reservoir (P : SaturatedPresentation S Data Components) (o : Data)
    (φ : Data → ℝ) (hφ : ∀ i, 0 ≤ φ i) (ho : φ o = 1)
    (hzero : ∀ e, (P.relation e).defect φ = 0)
    (κ : ℝ) (hκ : 0 < κ) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p)
    (hmax : ∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p) :
    ∃ A, 0 < (typePartition P.kind).mass φ A ∧ reservoir p A = 0 := by
  classical
  by_contra hnone
  have hres : ∀ A, 0 < (typePartition P.kind).mass φ A → 0 < reservoir p A := by
    intro A hA
    have hn : reservoir p A ≠ 0 := fun h => hnone ⟨A, hA, h⟩
    exact lt_of_le_of_ne (hp.1 _) (Ne.symm hn)
  let f : Kinds → ℝ := fun A =>
    if 0 < (typePartition P.kind).mass φ A then reservoir p A else 1
  have hf : ∀ A, 0 < f A := by
    intro A
    dsimp [f]
    split_ifs with h
    · exact hres A h
    · norm_num
  obtain ⟨δ, hδ, hbound⟩ := exists_positive_lower f hf
  let T : ℝ := ∑ i, φ i
  have hT : 0 < T := by
    have h := Finset.single_le_sum (fun i _ => hφ i) (Finset.mem_univ o)
    rw [ho] at h
    change 1 ≤ T at h
    linarith
  let t : ℝ := δ/T
  have ht : 0 < t := div_pos hδ hT
  have hr : ∀ A, t*(typePartition P.kind).mass φ A ≤ reservoir p A := by
    intro A
    have hA := mass_nonneg P.kind φ hφ A
    by_cases hpos : 0 < (typePartition P.kind).mass φ A
    · have hm : (typePartition P.kind).mass φ A ≤ T :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hφ i)
      calc
        t*(typePartition P.kind).mass φ A ≤ t*T := mul_le_mul_of_nonneg_left hm ht.le
        _ = δ := by dsimp [t]; field_simp
        _ ≤ reservoir p A := by simpa only [f, ite_eq_left hpos] using hbound A
    · have hz : (typePartition P.kind).mass φ A = 0 := le_antisymm (le_of_not_gt hpos) hA
      rw [hz, mul_zero]
      exact hp.1 _
  have hprob := probability_kernelShift P.kind p hp φ hφ t ht.le hr
  have hm := hmax (kernelShift P.kind p φ t) hprob
  rw [score_kernelShift P o κ p φ hzero ho t] at hm
  have ha : 0 ≤ core p o := hp.1 _
  have hlt : (core p o)^3 < (core p o+t)^3 := by
    nlinarith [sq_nonneg (core p o), sq_pos_of_pos ht]
  have hgain : 0 < κ*((core p o+t)^3-(core p o)^3) :=
    mul_pos hκ (sub_pos.mpr hlt)
  linarith

end TuranUniversality.StructuralThree.CompletedProfile
