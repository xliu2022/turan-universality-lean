module

public import TuranUniversality.StructuralThree.ActualShadowKernel
public import TuranUniversality.StructuralThree.WeightedRelationSums
public import Mathlib.Topology.Order.Basic

@[expose] public section

/-! # Original edge errors of a zero-shadow class partition

A partition of the original vertices controls both unwanted within-class
root shadows and missing between-class shadows.  The kernel error uses
the literal original root palette and is bounded by the uncolored pair
disagreement, since the total root mass is at most one.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualClusterErrors

open scoped BigOperators Classical Topology
open Filter ActualShadowKernel WeightedRelationSums

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Data]

theorem kernel_zero_of_nonadjacent (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (a b : Data) (hab : ¬ RootShadow.Adjacent H a b) : kernel H z a b = 0 := by
  unfold kernel
  apply Finset.sum_eq_zero
  intro r _
  have hr : {Sum.inl r,Sum.inr a,Sum.inr b} ∉ H.edges := fun h => hab ⟨r,h⟩
  simp only [hr,ite_false]

theorem kernel_le_rootMass (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (a b : Data) : kernel H z a b ≤ ∑ r, z r := by
  apply Finset.sum_le_sum
  intro r _
  split_ifs
  · exact le_rfl
  · exact hz r

theorem kernel_le_one (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hm : (∑ r, z r) ≤ 1) (a b : Data) : kernel H z a b ≤ 1 :=
  (kernel_le_rootMass H z hz a b).trans hm

theorem kernel_le_one_probability [Fintype Data] (H : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (x : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z x)) (a b : Data) :
    kernel H z a b ≤ 1 := by
  have hd : 0 ≤ ∑ a, x a := Finset.sum_nonneg (fun a _ => hp.1 (Sum.inr a))
  have hs : (∑ r, z r) + (∑ a, x a) = 1 := by
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hp.2
  exact kernel_le_one H z (fun r => hp.1 (Sum.inl r)) (by linarith) a b

def withinShadowMass (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (x : Data → ℝ) (c : Data → Data) : ℝ :=
  pairSum S x (fun a b => if c a = c b ∧ RootShadow.Adjacent H a b then 1 else 0)

def crossNonadjacentMass (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (x : Data → ℝ) (c : Data → Data) : ℝ :=
  pairSum S x (fun a b => if c a ≠ c b ∧ ¬ RootShadow.Adjacent H a b then 1 else 0)

def withinKernelMass (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ) (S : Finset Data)
    (x : Data → ℝ) (c : Data → Data) : ℝ :=
  pairSum S x (fun a b => if c a = c b then kernel H z a b else 0)

omit [Fintype Roots] in
theorem edit_eq (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (x : Data → ℝ) (c : Data → Data) :
    edit S x (fun a b => ¬ RootShadow.Adjacent H a b) c =
      withinShadowMass H S x c + crossNonadjacentMass H S x c := by
  rw [withinShadowMass,crossNonadjacentMass,← pairSum_add]
  unfold edit pairSum
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hc : c a = c b <;> by_cases ha : RootShadow.Adjacent H a b <;>
    simp [disagreement,hc,ha]

omit [Fintype Roots] in
theorem withinShadowMass_nonneg (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    0 ≤ withinShadowMass H S x c :=
  pairSum_nonneg S x hx _ (fun _ _ => by split_ifs <;> norm_num)

omit [Fintype Roots] in
theorem crossNonadjacentMass_nonneg (H : RGraph (Roots ⊕ Data) 3) (S : Finset Data)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    0 ≤ crossNonadjacentMass H S x c :=
  pairSum_nonneg S x hx _ (fun _ _ => by split_ifs <;> norm_num)

theorem withinKernelMass_nonneg (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (S : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (c : Data → Data) : 0 ≤ withinKernelMass H z S x c := by
  apply pairSum_nonneg S x hx
  intro a b
  split_ifs
  · exact kernel_nonneg H z hz a b
  · exact le_rfl

theorem withinKernelMass_le_shadow (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hm : (∑ r, z r) ≤ 1)
    (S : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    withinKernelMass H z S x c ≤ withinShadowMass H S x c := by
  apply pairSum_mono S x hx
  intro a _ b _
  by_cases hc : c a = c b
  · by_cases ha : RootShadow.Adjacent H a b
    · simpa only [hc,ha,and_self,ite_true] using kernel_le_one H z hz hm a b
    · simp [hc,ha,kernel_zero_of_nonadjacent H z a b ha]
  · simp only [hc,false_and,ite_false,le_refl]

theorem combined_le_edit (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hm : (∑ r, z r) ≤ 1)
    (S : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    withinKernelMass H z S x c + crossNonadjacentMass H S x c ≤
      edit S x (fun a b => ¬ RootShadow.Adjacent H a b) c := by
  rw [edit_eq]
  have h := withinKernelMass_le_shadow H z hz hm S x hx c
  linarith

theorem withinKernelMass_le_edit (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hm : (∑ r, z r) ≤ 1)
    (S : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    withinKernelMass H z S x c ≤ edit S x (fun a b => ¬ RootShadow.Adjacent H a b) c :=
  (le_add_of_nonneg_right (crossNonadjacentMass_nonneg H S x hx c)).trans
    (combined_le_edit H z hz hm S x hx c)

omit [Fintype Roots] in
theorem crossNonadjacentMass_le_edit (H : RGraph (Roots ⊕ Data) 3)
    (S : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (c : Data → Data) :
    crossNonadjacentMass H S x c ≤ edit S x (fun a b => ¬ RootShadow.Adjacent H a b) c := by
  rw [edit_eq]
  exact le_add_of_nonneg_left (withinShadowMass_nonneg H S x hx c)

variable {Index : Type w} {V : Index → Type v} [∀ i, DecidableEq (V i)]
  (H : ∀ i, RGraph (Roots ⊕ V i) 3) (S : ∀ i, Finset (V i))
  (z : Index → Roots → ℝ) (hz : ∀ i r, 0 ≤ z i r) (hm : ∀ i, (∑ r, z i r) ≤ 1)
  (x : ∀ i, V i → ℝ) (hx : ∀ i a, 0 ≤ x i a) (c : ∀ i, V i → V i)

include hz hm hx in
theorem withinKernelMass_tendsto_zero (l : Filter Index)
    (he : Tendsto (fun i => edit (S i) (x i) (fun a b => ¬ RootShadow.Adjacent (H i) a b)
      (c i)) l (𝓝 0)) :
    Tendsto (fun i => withinKernelMass (H i) (z i) (S i) (x i) (c i)) l (𝓝 0) :=
  squeeze_zero (fun i => withinKernelMass_nonneg (H i) (z i) (hz i) (S i) (x i) (hx i) (c i))
    (fun i => withinKernelMass_le_edit (H i) (z i) (hz i) (hm i) (S i) (x i) (hx i) (c i)) he

include hx in
omit [Fintype Roots] in
theorem crossNonadjacentMass_tendsto_zero (l : Filter Index)
    (he : Tendsto (fun i => edit (S i) (x i) (fun a b => ¬ RootShadow.Adjacent (H i) a b)
      (c i)) l (𝓝 0)) :
    Tendsto (fun i => crossNonadjacentMass (H i) (S i) (x i) (c i)) l (𝓝 0) :=
  squeeze_zero (fun i => crossNonadjacentMass_nonneg (H i) (S i) (x i) (hx i) (c i))
    (fun i => crossNonadjacentMass_le_edit (H i) (S i) (x i) (hx i) (c i)) he

end TuranUniversality.StructuralThree.ActualClusterErrors
