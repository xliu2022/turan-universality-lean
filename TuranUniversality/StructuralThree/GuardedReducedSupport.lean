module

public import TuranUniversality.StructuralThree.GuardedRootClone
public import TuranUniversality.StructuralThree.RootedRandomReduction

@[expose] public section

/-!
# Reduced coarse weights on the actual cloned outer graph

The finite reducer records pair coverage in the old outer graph. Its terminal
weighting has at most one positive coordinate in the protected endpoint set.
Consequently the row-collapse fixes every positive coordinate. Every root is
also fixed, including a root of weight zero. Root-shadow edges between positive
data coordinates therefore agree in the old and the literally cloned graphs.

This transfers the reducer's concrete reducedness conclusion to the actual
cloned graph. No endpoint-independence or positive-root hypothesis is needed.
The selected carrier need not belong to the endpoint set for this transfer.
-/

namespace TuranUniversality.StructuralThree.GuardedReducedSupport

universe u v
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

/-- Every positive coarse coordinate is fixed by the literal row-collapse. -/
theorem collapse_fixes_positive
    (U : Finset Data) (picked : Data) (y : Roots ⊕ Data → ℝ)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0)
    (v : Roots ⊕ Data) (hv : 0 < y v) :
    GuardedRootClone.collapse U picked v = v := by
  classical
  cases v with
  | inl i => rfl
  | inr a =>
      by_cases ha : a ∈ U
      · have hap : a = picked := by
          by_contra hne
          have hz := hsingle (Sum.inr a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
            (fun h => hne (Sum.inr.inj h))
          linarith
        subst a
        simp [GuardedRootClone.collapse]
      · exact GuardedRootClone.collapse_data_not_mem U picked a ha

variable [Fintype Roots] [Fintype Data]

/-- On positive coarse data vertices, literal cloning preserves exactly the
old root-shadow adjacency. A witnessing root may have weight zero. -/
theorem adjacent_clone_iff_of_positive
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (y : Roots ⊕ Data → ℝ)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0)
    (a b : Data) (ha : 0 < y (Sum.inr a)) (hb : 0 < y (Sum.inr b)) :
    RootShadow.Adjacent (GuardedRootClone.graph G U picked) a b ↔
      RootShadow.Adjacent G a b := by
  have hfa := collapse_fixes_positive U picked y hsingle (Sum.inr a) ha
  have hfb := collapse_fixes_positive U picked y hsingle (Sum.inr b) hb
  have himage (i : Roots) :
      ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)).image
          (GuardedRootClone.collapse U picked) = {Sum.inl i, Sum.inr a, Sum.inr b} := by
    simp only [Finset.image_insert, Finset.image_singleton,
      GuardedRootClone.collapse_root, hfa, hfb]
  constructor
  · rintro ⟨i, hi⟩
    have h := ((GuardedRootClone.mem_graph G U picked _).mp hi).2
    exact ⟨i, (himage i) ▸ h⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, (GuardedRootClone.mem_graph G U picked _).mpr ⟨G.uniform _ hi, ?_⟩⟩
    rw [himage i]
    exact hi

/-- The coarse terminal weighting is shadow-reduced on the actual clone. -/
theorem shadowReduced_clone
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (y : Roots ⊕ Data → ℝ)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0)
    (hred : RootedRandomReduction.ShadowReduced G y) :
    RootedRandomReduction.ShadowReduced (GuardedRootClone.graph G U picked) y := by
  intro a b ha hb hab
  exact (adjacent_clone_iff_of_positive G U picked y hsingle a b ha hb).mpr
    (hred a b ha hb hab)

/-- Actual finite pair coverage is retained when the outer graph is replaced
by the literal clone selected by the protected reduction. -/
theorem reduced_clone
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (U : Finset Data) (picked : Data) (y : Roots ⊕ Data → ℝ)
    (hsingle : ∀ v ∈ U.image Sum.inr, v ≠ Sum.inr picked → y v = 0)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices y) :
    FiniteDecoratedReduction.Reduced (GuardedRootClone.graph G U picked)
      RootedRandomReduction.dataVertices y := by
  apply (RootedRandomReduction.reduced_iff_shadow
    (GuardedRootClone.graph G U picked)
    (GuardedRootClone.graph_isOuter G houter U picked) y).mpr
  exact shadowReduced_clone G U picked y hsingle
    ((RootedRandomReduction.reduced_iff_shadow G houter y).mp hred)

end TuranUniversality.StructuralThree.GuardedReducedSupport
