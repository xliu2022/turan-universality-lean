module

public import TuranUniversality.StructuralThree.BaselinePatternRealization
public import TuranUniversality.StructuralThree.ReservoirProfileLimit
public import TuranUniversality.Density.FinitePatternPullback

@[expose] public section

/-! # Restoring repeated-role edges on the original vertex set

A quotient vertex can represent many original vertices. Pulling back its
simple graph can omit edges whose two original data vertices have the
same quotient image. These are genuine edge edits, bounded by the actual
empty-relation defect; no small root or neutral atom is required.
-/

open scoped BigOperators symmDiff

set_option backward.isDefEq.respectTransparency false

namespace TuranUniversality.Density

theorem pushforwardWeight_comp {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] [DecidableEq R] (f : V → W) (g : W → R) (x : V → ℝ) :
    pushforwardWeight g (pushforwardWeight f x) = pushforwardWeight (g ∘ f) x := by
  classical
  funext r
  calc
    _ = ∑ w, ∑ v : {v : V // f v = w}, if g (f v.val) = r then x v.val else 0 := by
      rw [StructuralThree.GuardedFiberWeights.fiber_sum_ite]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : g w = r
      · simp only [hw,ite_true,pushforwardWeight]
        apply Finset.sum_congr rfl
        intro v _
        simp [v.property,hw]
      · simp only [hw,ite_false]
        symm
        apply Finset.sum_eq_zero
        intro v _
        simp [v.property,hw]
    _ = ∑ v, if g (f v) = r then x v else 0 :=
      Fintype.sum_fiberwise f (fun v : V => if g (f v) = r then x v else 0)
    _ = _ := (StructuralThree.GuardedFiberWeights.fiber_sum_ite (g ∘ f) x r).symm

end TuranUniversality.Density

namespace TuranUniversality.StructuralThree.SaturatedReservoirEdit

open Weighted Density

variable {Roots Kinds Modules Data V : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Fintype Data] [DecidableEq Data]
  [Fintype V] [DecidableEq V]
  (S : ScalarData Roots Kinds Modules)

theorem pushforward_role (kind : Data → Kinds) (z : Roots → ℝ) (x : Data → ℝ) :
    pushforwardWeight (role kind) (Sum.elim z x) =
      Sum.elim z ((typePartition kind).mass x) := by
  funext a
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_sum_type]
  cases a with
  | inl r => simp [role]
  | inr k => simp [role,typePartition,TypePartition.mass,Finset.sum_filter]

theorem pattern_score_le (ρ : V → Roots ⊕ Kinds) (x : V → ℝ) (hx : ProbabilityWeights x) :
    ((ReservoirRolePattern.pattern S).graph ρ).edgePolynomial x ≤
      S.jointPhi (pushforwardWeight ρ x) := by
  have h := (ReservoirRolePattern.pattern S).weightedHomDensity_le_coordinate
    (RGraph.oneEdge 3) ρ x hx.1
  rw [RGraph.weightedHomDensity_oneEdge] at h
  have he := ReservoirRolePattern.edge_coordinate S (pushforwardWeight ρ x)
    (pushforwardWeight_probability ρ x hx)
  change (ReservoirRolePattern.pattern S).coordinate (RGraph.oneEdge 3)
    (pushforwardWeight ρ x) = _ at he
  rw [he] at h
  norm_num at h
  linarith

theorem empty_defect_le (kind : Data → Kinds) (z : Roots → ℝ) (x : Data → ℝ)
    (ω : ℝ) (hω : 0 ≤ ω) (hp : ProbabilityWeights (Sum.elim z x))
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition kind) → x a ≤ ω) :
    (presentation S kind).weightedDefect z x ≤ (Fintype.card Modules : ℝ)*ω := by
  have hz : ∀ r, 0 ≤ z r := fun r => hp.1 (Sum.inl r)
  have hx : ∀ a, 0 ≤ x a := fun a => hp.1 (Sum.inr a)
  have hr : 0 ≤ ∑ r, z r := Finset.sum_nonneg (fun r _ => hz r)
  have hd : 0 ≤ ∑ a, x a := Finset.sum_nonneg (fun a _ => hx a)
  have hsum : (∑ r, z r) + ∑ a, x a = 1 := by
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hp.2
  have hr1 : (∑ r, z r) ≤ 1 := by linarith
  have hd1 : (∑ a, x a) ≤ 1 := by linarith
  have hsquare (e : Modules) (A : Finset Data)
      (hA : A ⊆ (S.modules e).domain (typePartition kind)) :
      (∑ a ∈ A, (x a)^2) ≤ ω := by
    calc
      _ ≤ ∑ a ∈ A, ω*x a := Finset.sum_le_sum (fun a ha => by
        nlinarith [mul_le_mul_of_nonneg_right (hdom e a (hA ha)) (hx a)])
      _ = ω * ∑ a ∈ A, x a := (Finset.mul_sum _ _ _).symm
      _ ≤ ω * ∑ a, x a := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hx a)) hω
      _ ≤ ω := by nlinarith [mul_le_mul_of_nonneg_left hd1 hω]
  have hrel (e : Modules) : ((presentation S kind).relation e).defect x ≤ 2*ω := by
    simp only [presentation,ModuleRelation.defect,PartialMatching.defect,
      FiniteReservoirModel.emptyMatching,PartialMatching.leftMatched,PartialMatching.rightMatched,
      Finset.image_empty,Finset.sdiff_empty,Finset.sum_empty,zero_add]
    have hl := hsquare e ((S.modules e).leftVertices (typePartition kind)) Finset.subset_union_left
    have hr := hsquare e ((S.modules e).rightVertices (typePartition kind)) Finset.subset_union_right
    linarith
  have hmw (e : Modules) : 0 ≤ S.moduleWeight z e ∧ S.moduleWeight z e ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun r _ => hz r),?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => hz r)).trans hr1
  have hh : (∑ e, S.moduleWeight z e * ((presentation S kind).relation e).defect x)
      ≤ (Fintype.card Modules : ℝ) * (2*ω) := by
    calc
      _ ≤ ∑ e : Modules, (2*ω) := Finset.sum_le_sum (fun e _ => by
        calc
          _ ≤ S.moduleWeight z e * (2*ω) := mul_le_mul_of_nonneg_left (hrel e) (hmw e).1
          _ ≤ 2*ω := by nlinarith [mul_le_mul_of_nonneg_right (hmw e).2 (by positivity : 0 ≤ 2*ω)])
      _ = _ := by simp
  unfold SaturatedPresentation.weightedDefect
  linarith

theorem pullback_pattern_edit_le (kind : Data → Kinds) (f : V → Roots ⊕ Data)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ω : ℝ) (hω : 0 ≤ ω)
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition kind) →
      pushforwardWeight f x (Sum.inr a) ≤ ω) :
    (((presentation S kind).graph.inverseImage f).edgeSymmDifference
      ((ReservoirRolePattern.pattern S).graph (role kind ∘ f))).edgePolynomial x
      ≤ (Fintype.card Modules : ℝ)*ω := by
  let y := pushforwardWeight f x
  let z : Roots → ℝ := fun r => y (Sum.inl r)
  let d : Data → ℝ := fun a => y (Sum.inr a)
  have hsplit : y = Sum.elim z d := by funext v; cases v <;> rfl
  have hp : ProbabilityWeights (Sum.elim z d) := hsplit ▸ pushforwardWeight_probability f x hx
  have hsub : ((presentation S kind).graph.inverseImage f).edges ⊆
      ((ReservoirRolePattern.pattern S).graph (role kind ∘ f)).edges := by
    rw [graph_eq_pattern]
    exact (ReservoirRolePattern.pattern S).inverseImage_subset_graph _ _
  rw [RGraph.edgeSymmDifference_eq_difference hsub,RGraph.edgeDifference_polynomial _ _ hsub,
    RGraph.edgePolynomial_inverseImage]
  have ht := pattern_score_le S (role kind ∘ f) x hx
  rw [← pushforwardWeight_comp,show pushforwardWeight f x = y from rfl,hsplit,
    pushforward_role] at ht
  have hg := (presentation S kind).edgePolynomial z d
  change (presentation S kind).graph.edgePolynomial (Sum.elim z d) = _ at hg
  have hi : (presentation S kind).inner.edgePolynomial d = 0 := rfl
  rw [hi,add_zero] at hg
  change (presentation S kind).graph.edgePolynomial (Sum.elim z d) =
    S.phi z ((typePartition kind).mass d) - (presentation S kind).weightedDefect z d at hg
  have he := empty_defect_le S kind z d ω hω hp hdom
  change _ - (presentation S kind).graph.edgePolynomial y ≤ _
  rw [hsplit,hg]
  change _ ≤ S.phi z ((typePartition kind).mass d) at ht
  linarith

end TuranUniversality.StructuralThree.SaturatedReservoirEdit
