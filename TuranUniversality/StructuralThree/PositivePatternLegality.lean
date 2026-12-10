module

public import TuranUniversality.StructuralThree.GuardedCore
public import TuranUniversality.StructuralThree.RandomClonePolynomial
public import TuranUniversality.StructuralThree.FiniteDecoratedReduction

@[expose] public section

/-!
# Positive forbidden witnesses on a weighted finite model

This auxiliary predicate tests finite present-edge patterns only on vertices
of positive weight. The family is understood homomorphically (equivalently,
all overlap quotients are included in its ordinary forbidden basis).

In the manuscript, a positive pattern means a pattern witnessed by present
edges, regardless of vertex weights. The separate `EndpointPatternLegality`
module uses that weight-independent finite interpretation.

The following assertions do not silently cover forbidden nonedges.  Guarded
nonedges in the readback signature must be handled separately.
-/

namespace TuranUniversality.StructuralThree

universe u v
variable {V : Type u} {W : Type v}
  [DecidableEq V] [DecidableEq W] {r : ℕ}

/-- No member of F can map every vertex of a positive witness to a
strictly positive-weight target vertex. -/
def PositiveHomFree (F : Finset (FiniteGraph r)) (G : RGraph V r)
    (x : V → ℝ) : Prop :=
  ∀ A ∈ F, ¬ ∃ f : Fin A.1 → V, A.2.IsHom G f ∧
    ∀ a : Fin A.1, 0 < x (f a)

/-- Graph homomorphisms and shrinking positive support preserve all
finite positive forbidden witnesses simultaneously. -/
theorem PositiveHomFree.of_hom (F : Finset (FiniteGraph r))
    (G : RGraph V r) (H : RGraph W r) (x : V → ℝ) (y : W → ℝ)
    {f : W → V} (hf : H.IsHom G f)
    (hsupport : ∀ w, 0 < y w → 0 < x (f w))
    (hfree : PositiveHomFree F G x) : PositiveHomFree F H y := by
  intro A hA
  rintro ⟨g, hg, hpos⟩
  exact hfree A hA ⟨f ∘ g, hf.comp hg, fun a => hsupport (g a) (hpos a)⟩

theorem PositiveHomFree.of_support_subset
    (F : Finset (FiniteGraph r)) (G : RGraph V r)
    (x y : V → ℝ) (h : ∀ v, 0 < y v → 0 < x v)
    (hfree : PositiveHomFree F G x) : PositiveHomFree F G y := by
  exact PositiveHomFree.of_hom F G G x y (G.isHom_id) (by simpa using h) hfree

theorem PositiveHomFree.of_familyHomFree (F : Finset (FiniteGraph r))
    (G : RGraph V r) (x : V → ℝ)
    (h : familyHomFree F G) : PositiveHomFree F G x := by
  intro A hA
  rintro ⟨f, hf, _⟩
  exact h A hA ⟨f, hf⟩

namespace PositiveSupport

/-- A sampled old endpoint is already a positive coordinate; coarse
endpoint selection never turns an old zero coordinate positive. -/
theorem clone_positive_subset (x : V → ℝ) (U : Finset V)
    (u : V) (hu : 0 < x u) (v : V)
    (hv : 0 < RandomClone.weights x U u v) : 0 < x v := by
  by_cases hvU : v ∈ U
  · by_cases hvu : v = u
    · simpa [hvu] using hu
    · have hz := RandomClone.weights_other x U u v hvU hvu
      rw [hz] at hv
      exact False.elim (lt_irrefl (0 : ℝ) hv)
  · rw [RandomClone.weights_outside x U u v hvU] at hv
    exact hv

/-- Each surviving merge destination was positive before the merge. -/
theorem merge_positive_subset (x : V → ℝ)
    (a b : V) (hab : a ≠ b) (ha : 0 < x a) (v : V)
    (hv : 0 < RandomMerge.weights x a b v) : 0 < x v := by
  by_cases hva : v = a
  · simpa [hva] using ha
  · by_cases hvb : v = b
    · subst v
      rw [RandomMerge.weights_other x a b hab] at hv
      exact False.elim (lt_irrefl (0 : ℝ) hv)
    · rw [RandomMerge.weights_of_ne x a b v hva hvb] at hv
      exact hv

end PositiveSupport

namespace FiniteDecoratedReduction.Certificate

variable [Fintype V]
variable {G : RGraph V r} {D : Finset V} {c : V} {κ : ℝ} {x : V → ℝ}

/-- The existing finite reduction certificate already records strict
support monotonicity; this turns it into positive-grammar legality. -/
theorem all_positiveHomFree
    (C : FiniteDecoratedReduction.Certificate G D c κ x)
    (F : Finset (FiniteGraph r)) (hfree : PositiveHomFree F G x) :
    C.law.All (fun y => PositiveHomFree F G y) := by
  apply C.support_subset.imp
  intro y hy
  apply PositiveHomFree.of_support_subset F G x y _ hfree
  intro v hv
  have hmem : v ∈ RandomMerge.positiveSupport y :=
    (RandomMerge.mem_positiveSupport y v).mpr hv
  exact (RandomMerge.mem_positiveSupport x v).mp (hy hmem)

end FiniteDecoratedReduction.Certificate

end TuranUniversality.StructuralThree
