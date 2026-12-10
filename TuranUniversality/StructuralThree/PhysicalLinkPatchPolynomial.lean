module

public import TuranUniversality.StructuralThree.PhysicalLinkPatch

/-! # Signed polynomial identity for a retained-core pair patch -/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalLinkPatch

open scoped BigOperators
open PhysicalSubcoreExterior

variable {V : Type*} [DecidableEq V]

theorem weight_eq (A B : Finset (Finset V)) (K : Finset V) (x : V → ℝ) :
    (∑ e ∈ patch A B K, ∏ a ∈ e, x a) =
      (∑ e ∈ A, ∏ a ∈ e, x a) -
        (∑ e ∈ A, ∏ a ∈ e, outsideWeight K x a) +
        ∑ e ∈ B, ∏ a ∈ e, outsideWeight K x a := by
  classical
  have hd : Disjoint (A.filter (fun e => ¬ Disjoint e K))
      (B.filter (fun e => Disjoint e K)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2
  have hs : (∑ e ∈ A, ∏ a ∈ e, x a) =
      (∑ e ∈ A, if ¬ Disjoint e K then ∏ a ∈ e, x a else 0) +
        ∑ e ∈ A, if Disjoint e K then ∏ a ∈ e, x a else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : Disjoint e K <;> simp [he]
  rw [patch, Finset.sum_union hd, Finset.sum_filter, Finset.sum_filter]
  simp_rw [prod_outsideWeight]
  linarith

end TuranUniversality.StructuralThree.PhysicalLinkPatch
