module

public import TuranUniversality.StructuralThree.OrdinaryFrameDensity

@[expose] public section

/-! # Exact weighted sampling with two pinned data slots and one type slot -/

namespace TuranUniversality.StructuralThree.ThreeSlotDensity

open Weighted Density
open scoped BigOperators Classical

universe u v w
variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]

def Slot (a b : Data) (kind : Data → Kinds) (neutral : Kinds) :
    (Roots ⊕ Fin 3) → (Roots ⊕ Data) → Prop
  | .inl r, v => v = .inl r
  | .inr i, v => if i = 0 then v = .inr a else if i = 1 then v = .inr b
    else ∃ d, v = .inr d ∧ kind d = neutral

omit [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] in
theorem slot_iff (a b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (f : Roots ⊕ Fin 3 → Roots ⊕ Data) :
    (∀ i, Slot a b kind neutral i (f i)) ↔
      (∀ r, f (.inl r) = .inl r) ∧ f (.inr 0) = .inr a ∧ f (.inr 1) = .inr b ∧
        ∃ d, f (.inr 2) = .inr d ∧ kind d = neutral := by
  constructor
  · intro h
    refine ⟨fun r => h (.inl r),?_,?_,?_⟩
    · simpa [Slot] using h (.inr 0)
    · simpa [Slot] using h (.inr 1)
    · simpa [Slot] using h (.inr 2)
  · rintro ⟨hr,h0,h1,h2⟩ i
    cases i with
    | inl r => exact hr r
    | inr i =>
      fin_cases i
      · simpa [Slot] using h0
      · simpa [Slot] using h1
      · simpa [Slot] using h2

theorem mean (a b : Data) (kind : Data → Kinds) (neutral : Kinds)
    (z : Roots → ℝ) (x : Data → ℝ) :
    weightedMean (Sum.elim z x)
      (fun f : Roots ⊕ Fin 3 → Roots ⊕ Data => if ∀ i, Slot a b kind neutral i (f i) then 1 else 0) =
      (∏ r, z r)*x a*x b*(typePartition kind).mass x neutral := by
  classical
  rw [weightedMean_pointwise, Fintype.prod_sum_type]
  have hr : (∏ r : Roots, ∑ v : Roots ⊕ Data, if Slot a b kind neutral (.inl r) v then Sum.elim z x v else 0) = ∏ r, z r := by
    apply Finset.prod_congr rfl
    intro r _
    simp [Slot,Fintype.sum_sum_type]
  rw [hr, Fin.prod_univ_three]
  simp [Slot,Fintype.sum_sum_type,TypePartition.mass,typePartition,Finset.sum_filter]
  ring

end TuranUniversality.StructuralThree.ThreeSlotDensity
