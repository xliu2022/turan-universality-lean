module

public import TuranUniversality.StructuralThree.RootScalar

@[expose] public section

/-! # Actual type fibers and aggregation of indexed root blocks

These identities group finite sums on the original data and root carriers.
They do not replace different data vertices of the same type by one vertex.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w t

variable {Data : Type u} {Kinds : Type v}
  [DecidableEq Data] [Fintype Data] [DecidableEq Kinds] [Fintype Kinds]

/-- The actual fibers of a prescribed physical type assignment. -/
def typePartition (kind : Data → Kinds) :
    TypePartition (Finset.univ : Finset Data) Kinds where
  block A := Finset.univ.filter fun d => kind d = A
  disjoint := by
    intro A _ B _ hAB
    apply Finset.disjoint_left.mpr
    intro d hdA hdB
    exact hAB ((Finset.mem_filter.mp hdA).2.symm.trans (Finset.mem_filter.mp hdB).2)
  cover := by
    ext d
    simp

@[simp] theorem mem_typePartition (kind : Data → Kinds) (A : Kinds) (d : Data) :
    d ∈ (typePartition kind).block A ↔ kind d = A := by
  simp [typePartition]

/-- Group a contribution by type without identifying vertices of that type. -/
theorem sum_by_types (kind : Data → Kinds) (x : Data → ℝ) (f : Kinds → ℝ) :
    (∑ d, x d * f (kind d)) = ∑ A, f A * (typePartition kind).mass x A := by
  rw [← (typePartition kind).sum_blocks (fun d => x d * f (kind d))]
  apply Finset.sum_congr rfl
  intro A _
  rw [TypePartition.mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(mem_typePartition kind A d).mp hd, mul_comm]

theorem typeMass_mass (kind : Data → Kinds) (x : Data → ℝ) :
    typeMass ((typePartition kind).mass x) = ∑ d, x d :=
  (typePartition kind).sum_blocks x

theorem mass_nonneg (kind : Data → Kinds) (x : Data → ℝ)
    (hx : ∀ d, 0 ≤ x d) (A : Kinds) : 0 ≤ (typePartition kind).mass x A :=
  Finset.sum_nonneg fun d _ => hx d

namespace ScalarData

variable {Roots : Type w} {Modules : Type t}
  [DecidableEq Roots] [Fintype Roots] [DecidableEq Modules] [Fintype Modules]

omit [Fintype Kinds] in
/-- Aggregate an actual contribution over the disjoint indexed root blocks.
Unindexed roots have no module contribution. -/
theorem sum_moduleWeight (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Modules → ℝ) :
    (∑ e, S.moduleWeight z e * b e) =
      ∑ i, z i * (match S.rootBlock i with | none => 0 | some e => b e) := by
  simp only [moduleWeight, moduleRoots, Finset.sum_filter, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases S.rootBlock i <;> simp

omit [Fintype Kinds] in
theorem correction_eq_sum_roots (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    S.correction z y =
      ∑ i, z i * (match S.rootBlock i with
        | none => 0 | some e => (S.modules e).correction y) :=
  S.sum_moduleWeight z (fun e => (S.modules e).correction y)

end ScalarData

end TuranUniversality.StructuralThree
