module

public import TuranUniversality.StructuralThree.PhysicalSubcoreExterior
public import TuranUniversality.StructuralThree.ModuleReservoirEdit

/-! # Editing only those physical pairs wholly outside a retained core -/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalLinkPatch

open scoped BigOperators symmDiff
open PhysicalSubcoreExterior

variable {V : Type*} [DecidableEq V]

/-- Retain the first pair set on all pairs touching the named core, and
use the second set on pairs entirely outside. -/
def patch (A B : Finset (Finset V)) (K : Finset V) : Finset (Finset V) :=
  A.filter (fun e => ¬ Disjoint e K) ∪ B.filter (fun e => Disjoint e K)

theorem patch_uniform (A B : Finset (Finset V)) (K : Finset V)
    (hA : ∀ e ∈ A, e.card = 2) (hB : ∀ e ∈ B, e.card = 2)
    (e : Finset V) (he : e ∈ patch A B K) : e.card = 2 := by
  rcases Finset.mem_union.mp he with he | he
  · exact hA e (Finset.mem_filter.mp he).1
  · exact hB e (Finset.mem_filter.mp he).1

theorem symmDiff_patch (A B : Finset (Finset V)) (K : Finset V) :
    A ∆ patch A B K = (A ∆ B).filter (fun e => Disjoint e K) := by
  ext e
  by_cases he : Disjoint e K <;> simp [patch, Finset.mem_symmDiff, he]

theorem prod_outsideWeight (K e : Finset V) (x : V → ℝ) :
    (∏ a ∈ e, outsideWeight K x a) =
      if Disjoint e K then ∏ a ∈ e, x a else 0 := by
  classical
  by_cases hd : Disjoint e K
  · rw [ite_eq_left hd]
    exact Finset.prod_congr rfl fun a ha =>
      outsideWeight_of_notMem K x (fun hk => Finset.disjoint_left.mp hd ha hk)
  · rw [ite_eq_right hd]
    obtain ⟨a,ha,hk⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.prod_eq_zero ha (outsideWeight_of_mem K x hk)

/-- The literal symmetric difference has exactly the cost computed with
the unchanged exterior weights on the original carrier. -/
theorem edit_weight_eq (A B : Finset (Finset V)) (K : Finset V) (x : V → ℝ) :
    (∑ e ∈ A ∆ patch A B K, ∏ a ∈ e, x a) =
      ∑ e ∈ A ∆ B, ∏ a ∈ e, outsideWeight K x a := by
  rw [symmDiff_patch, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => (prod_outsideWeight K e x).symm

end TuranUniversality.StructuralThree.PhysicalLinkPatch
