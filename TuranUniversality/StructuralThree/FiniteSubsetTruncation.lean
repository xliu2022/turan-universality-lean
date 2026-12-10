module

public import TuranUniversality.StructuralThree.WeightedClusterSteps
public import TuranUniversality.Density.WeightedHomWeightDistance

@[expose] public section

/-! # Truncating a small part of a fixed weighted region

Inside a chosen region `E`, retain a positive-mass subset `T` and rescale
only its weights to the original mass of `E`. Every coordinate outside
`E` remains unchanged. Total mass is preserved and the L1 change is
exactly twice the discarded mass. For a 3-graph, the change of its actual
edge polynomial is at most the discarded mass.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteSubsetTruncation

open scoped BigOperators Classical
open WeightedRelationSums WeightedClusterSteps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {V : Type u} [DecidableEq V]

def weights (E T : Finset V) (x : V → ℝ) (a : V) : ℝ :=
  if a ∈ T then mass E x / mass T x * x a else if a ∈ E then 0 else x a

theorem split_mass {E T : Finset V} (hTE : T ⊆ E) (x : V → ℝ) :
    mass (E \ T) x + mass T x = mass E x := by
  have hd : Disjoint (E \ T) T :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 hb
  unfold mass
  rw [← Finset.sum_union hd,Finset.sdiff_union_of_subset hTE]

theorem outside (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (a : V) (ha : a ∉ E) :
    weights E T x a = x a := by
  have ht : a ∉ T := fun h => ha (hTE h)
  simp only [weights,ite_eq_right ht,ite_eq_right ha]

theorem selected (E T : Finset V) (x : V → ℝ) (a : V) (ha : a ∈ T) :
    weights E T x a = mass E x / mass T x * x a := by
  simp only [weights,ite_eq_left ha]

theorem removed (E T : Finset V) (x : V → ℝ) (a : V) (ha : a ∈ E \ T) :
    weights E T x a = 0 := by
  obtain ⟨he,ht⟩ := Finset.mem_sdiff.mp ha
  simp only [weights,ite_eq_right ht,ite_eq_left he]

theorem nonneg (E T : Finset V) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (hT : 0 < mass T x) (a : V) : 0 ≤ weights E T x a := by
  unfold weights
  split_ifs
  · exact mul_nonneg (div_nonneg (mass_nonneg E x hx) hT.le) (hx a)
  · exact le_rfl
  · exact hx a

theorem selected_ge (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (hT : 0 < mass T x) (a : V) (ha : a ∈ T) : x a ≤ weights E T x a := by
  rw [selected E T x a ha]
  have hr : 1 ≤ mass E x / mass T x := (le_div_iff₀ hT).mpr (by simpa using mass_mono hTE x hx)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (hx a)

theorem selected_mass (E T : Finset V) (x : V → ℝ) (hT : mass T x ≠ 0) :
    mass T (weights E T x) = mass E x := by
  unfold mass
  calc
    _ = ∑ a ∈ T,(mass E x / mass T x) * x a :=
      Finset.sum_congr rfl (fun a ha => selected E T x a ha)
    _ = (mass E x / mass T x) * mass T x := (Finset.mul_sum _ _ _).symm
    _ = _ := div_mul_cancel₀ _ hT

theorem removed_mass (E T : Finset V) (x : V → ℝ) : mass (E \ T) (weights E T x) = 0 :=
  Finset.sum_eq_zero (fun a ha => removed E T x a ha)

theorem region_mass (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (hT : mass T x ≠ 0) :
    mass E (weights E T x) = mass E x := by
  have h := split_mass hTE (weights E T x)
  rw [removed_mass E T x,selected_mass E T x hT,zero_add] at h
  exact h.symm

theorem disjoint_mass (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ)
    (S : Finset V) (hSE : Disjoint S E) : mass S (weights E T x) = mass S x :=
  Finset.sum_congr rfl fun a ha => outside E T hTE x a
    (fun he => Finset.disjoint_left.mp hSE ha he)

section Finite

variable [Fintype V]

theorem sum_weights (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (hT : mass T x ≠ 0) :
    (∑ a,weights E T x a) = ∑ a,x a := by
  have hE := region_mass E T hTE x hT
  have hout : mass (Finset.univ \ E) (weights E T x) = mass (Finset.univ \ E) x :=
    Finset.sum_congr rfl fun a ha => outside E T hTE x a (Finset.mem_sdiff.mp ha).2
  have h₀ := split_mass (Finset.subset_univ E) x
  have h₁ := split_mass (Finset.subset_univ E) (weights E T x)
  change mass Finset.univ (weights E T x) = mass Finset.univ x
  linarith

theorem probabilityWeights (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ)
    (hx : ProbabilityWeights x) (hT : 0 < mass T x) : ProbabilityWeights (weights E T x) :=
  ⟨nonneg E T x hx.1 hT,(sum_weights E T hTE x (ne_of_gt hT)).trans hx.2⟩

theorem l1_eq (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (hT : 0 < mass T x) :
    (∑ a,|weights E T x a - x a|) = 2 * mass (E \ T) x := by
  let d := fun a => |weights E T x a - x a|
  have hselected : mass T d = mass E x - mass T x := by
    calc
      _ = ∑ a ∈ T,(weights E T x a - x a) :=
        Finset.sum_congr rfl fun a ha => abs_of_nonneg
          (sub_nonneg.mpr (selected_ge E T hTE x hx hT a ha))
      _ = mass T (weights E T x) - mass T x := Finset.sum_sub_distrib (weights E T x) x
      _ = _ := by rw [selected_mass E T x (ne_of_gt hT)]
  have hremoved : mass (E \ T) d = mass (E \ T) x := by
    apply Finset.sum_congr rfl
    intro a ha
    dsimp only [d]
    rw [removed E T x a ha,zero_sub,abs_neg,abs_of_nonneg (hx a)]
  have hout : mass (Finset.univ \ E) d = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    dsimp only [d]
    rw [outside E T hTE x a (Finset.mem_sdiff.mp ha).2,sub_self,abs_zero]
  have hregion := split_mass hTE d
  have hall := split_mass (Finset.subset_univ E) d
  have horiginal := split_mass hTE x
  change mass Finset.univ d = 2 * mass (E \ T) x
  linarith

theorem l1_reverse_eq (E T : Finset V) (hTE : T ⊆ E) (x : V → ℝ) (hx : ∀ a,0 ≤ x a)
    (hT : 0 < mass T x) :
    (∑ a,|x a - weights E T x a|) = 2 * mass (E \ T) x := by
  simpa only [abs_sub_comm] using l1_eq E T hTE x hx hT

/-- Every finite test, including tests with isolated vertices, is preserved
up to twice its number of vertices times the discarded mass. -/
theorem homDensity_change {U : Type v} [Fintype U] [DecidableEq U] {r : ℕ}
    (F : RGraph U r) (G : RGraph V r) (E T : Finset V) (hTE : T ⊆ E)
    (x : V → ℝ) (hx : ProbabilityWeights x) (hT : 0 < mass T x) :
    |F.weightedHomDensity G x - F.weightedHomDensity G (weights E T x)| ≤
      2 * Fintype.card U * mass (E \ T) x := by
  have h := F.weightedHomDensity_weights_abs_sub_le G x (weights E T x) hx
    (probabilityWeights E T hTE x hx hT)
  rw [l1_reverse_eq E T hTE x hx.1 hT] at h
  convert h using 1
  ring

/-- For 3-graphs the unnormalized edge polynomial changes by at most the
discarded vertex mass; the graph itself and all forbidden-pattern facts remain fixed. -/
theorem score_change (G : RGraph V 3) (E T : Finset V) (hTE : T ⊆ E)
    (x : V → ℝ) (hx : ProbabilityWeights x) (hT : 0 < mass T x) :
    |G.edgePolynomial x - G.edgePolynomial (weights E T x)| ≤ mass (E \ T) x := by
  have h := homDensity_change (RGraph.oneEdge 3) G E T hTE x hx hT
  rw [RGraph.weightedHomDensity_oneEdge,RGraph.weightedHomDensity_oneEdge] at h
  norm_num only [Fintype.card_fin,Nat.factorial, Nat.cast_ofNat] at h
  have he : |6 * G.edgePolynomial x - 6 * G.edgePolynomial (weights E T x)| =
      6 * |G.edgePolynomial x - G.edgePolynomial (weights E T x)| := by
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [he] at h
  linarith

end Finite

theorem unchanged_polynomial {r : ℕ} (G : RGraph V r) (E T : Finset V) (hTE : T ⊆ E)
    (x : V → ℝ) (hG : ∀ e ∈ G.edges,∀ a ∈ e,a ∉ E) :
    G.edgePolynomial (weights E T x) = G.edgePolynomial x := by
  apply Finset.sum_congr rfl
  intro e he
  exact Finset.prod_congr rfl fun a ha => outside E T hTE x a (hG e he a ha)

end TuranUniversality.StructuralThree.FiniteSubsetTruncation
