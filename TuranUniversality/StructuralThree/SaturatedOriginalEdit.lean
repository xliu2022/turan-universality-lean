module

public import TuranUniversality.StructuralThree.ReservoirPullbackEdit
public import TuranUniversality.Density.EditPullback

@[expose] public section

/-! # Actual original-vertex template edits from physical atom bounds -/

open scoped BigOperators symmDiff Topology

namespace TuranUniversality.RGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

omit [Fintype V] in
theorem edgePolynomial_symmDifference_triangle (G H K : RGraph V r)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    (G.edgeSymmDifference K).edgePolynomial x ≤
      (G.edgeSymmDifference H).edgePolynomial x + (H.edgeSymmDifference K).edgePolynomial x := by
  have hsub : (G.edgeSymmDifference K).edges ⊆
      (G.edgeSymmDifference H).edges ∪ (H.edgeSymmDifference K).edges := by
    intro e he
    simp only [edgeSymmDifference,Finset.mem_symmDiff,Finset.mem_union] at he ⊢
    tauto
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Finset.prod_nonneg (fun v _ => hx v))).trans
    (StructuralThree.ModuleReservoirEdit.sum_union_le _ _ x hx)

end TuranUniversality.RGraph

namespace TuranUniversality.StructuralThree.SaturatedReservoirEdit

open Density Filter

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules Data Components V : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Fintype Data] [DecidableEq Data]
  [Fintype Components] [Fintype V] [DecidableEq V]
  {S : ScalarData Roots Kinds Modules}

theorem original_edit_le (P : SaturatedPresentation S Data Components)
    (hP : ∀ e, TwoLeaf (P.relation e)) (f : V → Roots ⊕ Data)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ω : ℝ) (hω : 0 ≤ ω)
    (hdom : ∀ e a, a ∈ (S.modules e).domain (typePartition P.kind) →
      pushforwardWeight f x (Sum.inr a) ≤ ω) :
    ((P.graph.inverseImage f).edgeSymmDifference
      ((ReservoirRolePattern.pattern S).graph (role P.kind ∘ f))).edgePolynomial x
      ≤ ((Fintype.card Modules : ℝ)+2)*ω +
        P.inner.edgePolynomial (fun a => pushforwardWeight f x (Sum.inr a)) := by
  let y := pushforwardWeight f x
  let z : Roots → ℝ := fun r => y (Sum.inl r)
  let d : Data → ℝ := fun a => y (Sum.inr a)
  have hsplit : y = Sum.elim z d := by funext v; cases v <;> rfl
  have hp : ProbabilityWeights (Sum.elim z d) := hsplit ▸ pushforwardWeight_probability f x hx
  have hfirst := edge_edit_le_probability P hP z d ω hω hp hdom
  have hsecond := pullback_pattern_edit_le S P.kind f x hx ω hω hdom
  have ht := (P.graph.inverseImage f).edgePolynomial_symmDifference_triangle
    ((presentation S P.kind).graph.inverseImage f)
    ((ReservoirRolePattern.pattern S).graph (role P.kind ∘ f)) x hx.1
  rw [RGraph.edgeSymmDifference_inverseImage,RGraph.edgePolynomial_inverseImage] at ht
  change _ ≤ (P.graph.edgeSymmDifference (presentation S P.kind).graph).edgePolynomial y + _ at ht
  rw [hsplit] at ht
  change _ ≤ ((Fintype.card Modules : ℝ)+2)*ω + P.inner.edgePolynomial d
  linarith

universe u c v

theorem original_edit_tendsto_zero
    {Data : ℕ → Type u} [∀ n, Fintype (Data n)] [∀ n, DecidableEq (Data n)]
    {Components : ℕ → Type c} [∀ n, Fintype (Components n)]
    {V : ℕ → Type v} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (P : ∀ n, SaturatedPresentation S (Data n) (Components n))
    (hP : ∀ n e, TwoLeaf ((P n).relation e)) (f : ∀ n, V n → Roots ⊕ Data n)
    (x : ∀ n, V n → ℝ) (hx : ∀ n, ProbabilityWeights (x n))
    (ω : ℕ → ℝ) (hω : ∀ n, 0 ≤ ω n)
    (hdom : ∀ n e a, a ∈ (S.modules e).domain (typePartition (P n).kind) →
      pushforwardWeight (f n) (x n) (Sum.inr a) ≤ ω n)
    (hsmall : Tendsto ω atTop (𝓝 0))
    (hinner : Tendsto (fun n => (P n).inner.edgePolynomial
      (fun a => pushforwardWeight (f n) (x n) (Sum.inr a))) atTop (𝓝 0)) :
    Tendsto (fun n => (((P n).graph.inverseImage (f n)).edgeSymmDifference
      ((ReservoirRolePattern.pattern S).graph (role (P n).kind ∘ f n))).edgePolynomial (x n))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => RGraph.edgePolynomial_nonneg _ (hx n).1)
    (fun n => original_edit_le (P n) (hP n) (f n) (x n) (hx n) (ω n) (hω n) (hdom n))
  simpa only [mul_zero,add_zero] using
    (hsmall.const_mul ((Fintype.card Modules : ℝ)+2)).add hinner

end TuranUniversality.StructuralThree.SaturatedReservoirEdit
