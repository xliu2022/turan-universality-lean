module

public import TuranUniversality.StructuralThree.WeightedClusterSteps
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # A dimension-free weighted cluster removal theorem

For a reflexive symmetric relation with total vertex mass at most one,
there is an equivalence-class assignment whose ordered-pair discrepancy
is at most `2 ε + 3 D / ε²`, where `D` is the weighted number of centered
nontransitive triples. The proof removes low-degree vertices individually
and otherwise places a pivot's entire neighborhood in one class.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.WeightedClusterRemoval

open scoped BigOperators Classical Topology
open Filter WeightedRelationSums WeightedClusterSteps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v
variable {V : Type u}

theorem exists_partition_on (S : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (R : V → V → Prop) (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (ε : ℝ) (hε : 0 < ε) (D : ℝ) (hD : defect S x R ≤ D) :
    ∃ c : V → V,(∀ a ∈ S,c a ∈ S) ∧
      edit S x R c ≤ (2 * ε + 3 * D / ε ^ 2) * mass S x := by
  revert hD
  refine Finset.strongInductionOn S ?_
  intro S ih hD
  have hD0 : 0 ≤ D := (defect_nonneg S x hx R).trans hD
  have hA : 0 ≤ 3 * D / ε ^ 2 := div_nonneg (by positivity) (sq_nonneg ε)
  by_cases hS : S = ∅
  · subst S
    exact ⟨id,by simp,by simp [edit,pairSum,mass]⟩
  by_cases hlow : ∃ p ∈ S,degree S x R p < ε
  · obtain ⟨p,hp,hdeg⟩ := hlow
    have hCS : ({p} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hp
    have hlt : S \ {p} ⊂ S := Finset.sdiff_ssubset hCS (Finset.singleton_nonempty p)
    obtain ⟨c,hc,he⟩ := ih (S \ {p}) hlt ((defect_mono Finset.sdiff_subset x hx R).trans hD)
    refine ⟨assign {p} p c,assign_maps hCS (Finset.mem_singleton_self p) c hc,?_⟩
    have hstep := isolate_edit_le S x hx R href hsymm p hp c hc
    have hsmall := mul_le_mul_of_nonneg_left hdeg.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hx p))
    have hnonneg := mul_nonneg hA (hx p)
    have hm := mass_split hCS x
    simp only [mass,Finset.sum_singleton] at hm
    change mass (S \ {p}) x + x p = mass S x at hm
    nlinarith
  · have hhigh : ∀ p ∈ S,ε ≤ degree S x R p := by
      push Not at hlow
      exact hlow
    obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hm : ε ≤ mass S x := (hhigh q hq).trans
      (mass_mono (Finset.filter_subset (R q) S) x hx)
    have hmpos : 0 < mass S x := hε.trans_le hm
    have hdiv0 : 0 ≤ 3 * D / ε := div_nonneg (by positivity) hε.le
    have heq : 3 * D / ε * ε = 3 * D := by field_simp
    have havg : (∑ p ∈ S,x p * pivotError S x R p) ≤ (3 * D / ε) * mass S x := by
      rw [pivot_average]
      have hm' := mul_le_mul_of_nonneg_left hm hdiv0
      nlinarith
    obtain ⟨p,hp,_,herr⟩ := exists_weighted_le S x (pivotError S x R) hx hmpos (3 * D / ε) havg
    have hCS : neighbors S R p ⊆ S := Finset.filter_subset (R p) S
    have hpC : p ∈ neighbors S R p := Finset.mem_filter.mpr ⟨hp,href p⟩
    have hlt : S \ neighbors S R p ⊂ S := Finset.sdiff_ssubset hCS ⟨p,hpC⟩
    obtain ⟨c,hc,he⟩ := ih (S \ neighbors S R p) hlt
      ((defect_mono Finset.sdiff_subset x hx R).trans hD)
    refine ⟨assign (neighbors S R p) p c,assign_maps hCS hpC c hc,?_⟩
    have hstep := pivot_edit_le S x hx R href hsymm p hp c hc
    have heq' : 3 * D / ε ^ 2 * ε = 3 * D / ε := by field_simp
    have hlocal : pivotError S x R p ≤ (3 * D / ε ^ 2) * degree S x R p := by
      have hm' := mul_le_mul_of_nonneg_left (hhigh p hp) hA
      linarith
    have hn : 0 ≤ degree S x R p := mass_nonneg _ x hx
    have hnonneg : 0 ≤ 2 * ε * degree S x R p := by positivity
    have hm' := mass_split hCS x
    change mass (S \ neighbors S R p) x + degree S x R p = mass S x at hm'
    nlinarith

section Finite

variable [Fintype V]

theorem exists_minimizer (x : V → ℝ) (R : V → V → Prop) :
    ∃ c : V → V,∀ d : V → V,edit Finset.univ x R c ≤ edit Finset.univ x R d := by
  obtain ⟨c,_,hc⟩ := Finset.exists_min_image (Finset.univ : Finset (V → V))
    (edit Finset.univ x R) ⟨id,Finset.mem_univ id⟩
  exact ⟨c,fun d => hc d (Finset.mem_univ d)⟩

/-- A fixed best equivalence-class assignment on the original carrier. -/
def cluster (x : V → ℝ) (R : V → V → Prop) : V → V :=
  Classical.choose (exists_minimizer x R)

theorem cluster_minimal (x : V → ℝ) (R : V → V → Prop) (c : V → V) :
    edit Finset.univ x R (cluster x R) ≤ edit Finset.univ x R c :=
  Classical.choose_spec (exists_minimizer x R) c

/-- The error bound depends only on the bad-triple mass and the chosen
threshold, never on the number or smallest mass of vertices. -/
theorem edit_le (x : V → ℝ) (hx : ∀ a,0 ≤ x a) (hm : mass Finset.univ x ≤ 1)
    (R : V → V → Prop) (href : ∀ a,R a a) (hsymm : ∀ a b,R a b → R b a)
    (ε : ℝ) (hε : 0 < ε) :
    edit Finset.univ x R (cluster x R) ≤ 2 * ε + 3 * defect Finset.univ x R / ε ^ 2 := by
  obtain ⟨c,_,hc⟩ := exists_partition_on Finset.univ x hx R href hsymm ε hε
    (defect Finset.univ x R) le_rfl
  have hnonneg : 0 ≤ 2 * ε + 3 * defect Finset.univ x R / ε ^ 2 := by
    have hD := defect_nonneg Finset.univ x hx R
    positivity
  calc
    _ ≤ edit Finset.univ x R c := cluster_minimal x R c
    _ ≤ (2 * ε + 3 * defect Finset.univ x R / ε ^ 2) * mass Finset.univ x := hc
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm hnonneg

end Finite

/-- On varying finite original carriers, vanishing nontransitivity gives
a fixed choice of class maps with vanishing ordered-pair disagreement. -/
theorem edit_tendsto_zero {I : Type v} {X : I → Type u} [∀ i,Fintype (X i)]
    (x : ∀ i,X i → ℝ) (hx : ∀ i a,0 ≤ x i a)
    (hm : ∀ i,mass Finset.univ (x i) ≤ 1)
    (R : ∀ i,X i → X i → Prop) (href : ∀ i a,R i a a)
    (hsymm : ∀ i a b,R i a b → R i b a)
    (l : Filter I)
    (hD : Tendsto (fun i => defect Finset.univ (x i) (R i)) l (𝓝 0)) :
    Tendsto (fun i => edit Finset.univ (x i) (R i) (cluster (x i) (R i))) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun i => ha.trans_le (edit_nonneg _ _ (hx i) _ _)
  · intro b hb
    let ε := b / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hδ : 0 < b * ε ^ 2 / 12 := by positivity
    filter_upwards [(tendsto_order.mp hD).2 _ hδ] with i hi
    have hsmall : 3 * defect Finset.univ (x i) (R i) / ε ^ 2 < b / 4 := by
      apply (div_lt_iff₀ (sq_pos_of_pos hε)).mpr
      nlinarith
    have hbound := edit_le (x i) (hx i) (hm i) (R i) (href i) (hsymm i) ε hε
    dsimp [ε] at hbound hsmall
    linarith

end TuranUniversality.StructuralThree.WeightedClusterRemoval
