module

public import TuranUniversality.StructuralThree.GuardedRowCloneScore

@[expose] public section

/-!
# The missing literal-clone / concentrated-weight identification

The vertex-map pullback formula was already available, but its right side
used an abstract fiber sum.  This file proves that the fiber sum for the
specific guarded row-collapse is *exactly* the concentrated random-clone
weight appearing in the previously verified expectation calculation.

No probabilistic or forbidden-family assumption is needed for this identity.
The chosen carrier is required to belong to the collapsed endpoint set.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.GuardedFiberWeights

open TuranUniversality.Density

universe u v w
variable {Roots : Type u} {Data : Type v} {V : Type w}
  [Fintype Roots] [Fintype Data] [DecidableEq Roots] [DecidableEq Data]

/-- A fiber sum is a finite sum with an explicit equality test. -/
theorem fiber_sum_ite {A B : Type*} [Fintype A] [DecidableEq B]
    (f : A → B) (x : A → ℝ) (b : B) :
    pushforwardWeight f x b = ∑ a : A, if f a = b then x a else 0 := by
  classical
  unfold pushforwardWeight
  rw [← Finset.sum_filter, Finset.sum_subtype _
    (p := fun a : A => f a = b)
    (by intro a; simp only [Finset.mem_filter, Finset.mem_univ, true_and])]

/-- Collapsing data vertices fixes every root coordinate. -/
theorem root_weight (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (picked : Data) (i : Roots) :
    pushforwardWeight (GuardedRootClone.collapse U picked) x (Sum.inl i) =
      x (Sum.inl i) := by
  classical
  rw [fiber_sum_ite, Fintype.sum_sum_type]
  simp [GuardedRootClone.collapse]

/-- The selected carrier obtains precisely the total old endpoint mass. -/
theorem carrier_weight (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (picked : Data) (hp : picked ∈ U) :
    pushforwardWeight (GuardedRootClone.collapse U picked) x (Sum.inr picked) =
      RandomClone.mass x (U.image Sum.inr) := by
  classical
  have hmem (a : Data) :
      (if a ∈ U then picked else a) = picked ↔ a ∈ U := by
    by_cases ha : a ∈ U
    · simp [ha]
    · have hne : a ≠ picked := by
        intro heq
        exact ha (heq ▸ hp)
      simp [ha, hne]
  calc
    _ = ∑ a ∈ U, x (Sum.inr a) := by
      rw [fiber_sum_ite, Fintype.sum_sum_type]
      simp [GuardedRootClone.collapse, hmem, Finset.sum_filter]
    _ = RandomClone.mass x (U.image Sum.inr) := by
      unfold RandomClone.mass
      rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]

/-- An endpoint other than the carrier receives zero pushed-forward mass. -/
theorem noncarrier_weight (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (picked b : Data) (hb : b ∈ U) (hne : b ≠ picked) :
    pushforwardWeight (GuardedRootClone.collapse U picked) x (Sum.inr b) = 0 := by
  classical
  have hnone (a : Data) : (if a ∈ U then picked else a) ≠ b := by
    by_cases ha : a ∈ U
    · simp [ha, Ne.symm hne]
    · have hab : a ≠ b := by
        intro heq
        exact ha (heq ▸ hb)
      simp [ha, hab]
  rw [fiber_sum_ite, Fintype.sum_sum_type]
  simp [GuardedRootClone.collapse, hnone]

/-- A data position outside the endpoint set keeps its original weight. -/
theorem exterior_weight (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (picked b : Data) (hp : picked ∈ U) (hb : b ∉ U) :
    pushforwardWeight (GuardedRootClone.collapse U picked) x (Sum.inr b) =
      x (Sum.inr b) := by
  classical
  have hpb : picked ≠ b := by
    intro heq
    exact hb (heq ▸ hp)
  have hmem (a : Data) :
      (if a ∈ U then picked else a) = b ↔ a = b := by
    by_cases ha : a ∈ U
    · have hab : a ≠ b := by
        intro heq
        exact hb (heq ▸ ha)
      simp [ha, hpb, hab]
    · simp [ha]
  rw [fiber_sum_ite, Fintype.sum_sum_type]
  simp [GuardedRootClone.collapse, hmem]

/-- An actual row-collapse's fiber weights are the coarse weights, exactly. -/
theorem pushforward_eq_cloneWeights (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (picked : Data) (hp : picked ∈ U) :
    pushforwardWeight (GuardedRootClone.collapse U picked) x =
      RandomClone.weights x (U.image Sum.inr) (Sum.inr picked) := by
  classical
  funext v
  cases v with
  | inl i =>
      rw [root_weight]
      simp [RandomClone.weights]
  | inr b =>
      by_cases hb : b ∈ U
      · by_cases hbp : b = picked
        · subst b
          rw [carrier_weight x U picked hp]
          exact (RandomClone.weights_self x (U.image Sum.inr)
            (Sum.inr picked) (Finset.mem_image.mpr ⟨picked, hp, rfl⟩)).symm
        · rw [noncarrier_weight x U picked b hb hbp]
          exact (RandomClone.weights_other x (U.image Sum.inr)
            (Sum.inr picked) (Sum.inr b)
            (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
            (by exact fun h => hbp (Sum.inr.inj h))).symm
      · rw [exterior_weight x U picked b hp hb]
        have hnot : Sum.inr b ∉ U.image Sum.inr := by
          intro h
          obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h
          exact hb ((Sum.inr.inj hab) ▸ ha)
        exact (RandomClone.weights_outside x (U.image Sum.inr)
          (Sum.inr picked) (Sum.inr b) hnot).symm

/-- There is no missing fiber-weight hypothesis in the actual cloned score. -/
theorem literal_clone_score (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (picked : Data) (hp : picked ∈ U) :
    (GuardedRootClone.graph G U picked).edgePolynomial x =
      G.edgePolynomial (RandomClone.weights x (U.image Sum.inr)
        (Sum.inr picked)) := by
  rw [GuardedRowCloneScore.cloned_outer_score_pushforward,
    pushforward_eq_cloneWeights x U picked hp]

end TuranUniversality.StructuralThree.GuardedFiberWeights
