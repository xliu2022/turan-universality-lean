module

public import TuranUniversality.StructuralThree.StructuralPhysicalTypes
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! # Physical type numbering reserving the three rigid frame codes

The payload, phase and neutral types receive indices 0, 1 and 2.
Numbering the remaining finite machine states cannot change these three.
-/

namespace TuranUniversality.StructuralThree.ReservedKindIndex

open StructuralPhysicalTypes

universe u
variable {State : Type u} (terminal : State → Bool)

abbrev Rest := State ⊕ (State ⊕ Nonterminal State terminal)

def front : Kind State terminal ≃ Fin 3 ⊕ Rest terminal where
  toFun
    | .inl s => .inr (.inl s)
    | .inr (.inl s) => .inr (.inr (.inl s))
    | .inr (.inr (.inl s)) => .inr (.inr (.inr s))
    | .inr (.inr (.inr i)) => .inl i
  invFun
    | .inl i => .inr (.inr (.inr i))
    | .inr (.inl s) => .inl s
    | .inr (.inr (.inl s)) => .inr (.inl s)
    | .inr (.inr (.inr s)) => .inr (.inr (.inl s))
  left_inv := by rintro (s | (s | (s | i))) <;> rfl
  right_inv := by rintro (i | (s | (s | s))) <;> rfl

variable [Fintype State]

theorem card_eq : 3 + Fintype.card (Rest terminal) = Fintype.card (Kind State terminal) := by
  simpa using (Fintype.card_congr (front terminal)).symm

noncomputable def index : Kind State terminal ≃ Fin (Fintype.card (Kind State terminal)) :=
  (front terminal).trans ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans
    (finSumFinEquiv.trans (finCongr (card_eq terminal))))

@[simp] theorem index_special (i : Fin 3) :
    index terminal (.inr (.inr (.inr i))) = ⟨i.val, lt_of_lt_of_le i.isLt (kind_card_ge_three terminal)⟩ := by
  apply Fin.ext
  rfl

@[simp] theorem index_payload : index terminal (payload terminal) = ⟨0, by have := kind_card_ge_three terminal; omega⟩ :=
  index_special terminal 0
@[simp] theorem index_phase : index terminal (phase terminal) = ⟨1, by have := kind_card_ge_three terminal; omega⟩ :=
  index_special terminal 1
@[simp] theorem index_neutral : index terminal (neutral terminal) = ⟨2, by have := kind_card_ge_three terminal; omega⟩ :=
  index_special terminal 2

end TuranUniversality.StructuralThree.ReservedKindIndex
