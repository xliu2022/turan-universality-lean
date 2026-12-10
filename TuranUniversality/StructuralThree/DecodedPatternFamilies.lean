module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-! # Explicit finite families of decoded patterns

Equality is decided from the natural number of positions and the finite
atom set. This supports ordinary finite images and unions of dependent
patterns without relying on a classical equality oracle.
-/

namespace TuranUniversality.StructuralThree.DecodedPatternFamilies

open DecodedGuardedPatterns

universe u v w t

variable {Kind : Type w} {Block : Type t} [DecidableEq Kind] [DecidableEq Block]

@[instance_reducible] def patternDecidableEq : DecidableEq (Pattern Kind Block) := by
  intro P Q
  rcases P with ⟨n, A⟩
  rcases Q with ⟨m, B⟩
  by_cases h : n = m
  · subst m
    by_cases hAB : A = B
    · exact isTrue (hAB ▸ rfl)
    · exact isFalse (fun hPQ => hAB (by cases hPQ; rfl))
  · exact isFalse (fun hPQ => h (congrArg Pattern.count hPQ))

attribute [instance] patternDecidableEq

/-- The actual finite image of a rule generator. -/
def generated {Index : Type*} [DecidableEq Index] (I : Finset Index)
    (make : Index → Pattern Kind Block) : Finset (Pattern Kind Block) := I.image make

@[simp] theorem mem_generated {Index : Type*} [DecidableEq Index]
    (I : Finset Index) (make : Index → Pattern Kind Block) (P : Pattern Kind Block) :
    P ∈ generated I make ↔ ∃ i ∈ I, make i = P := Finset.mem_image

theorem generated_card_le {Index : Type*} [DecidableEq Index]
    (I : Finset Index) (make : Index → Pattern Kind Block) :
    (generated I make).card ≤ I.card := Finset.card_image_le

variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]

/-- A generated finite list is free exactly when each generating rule is free. -/
theorem free_generated {Index : Type*} [DecidableEq Index]
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (I : Finset Index)
    (make : Index → Pattern Kind Block) :
    Free E block (generated I make) G J ↔ ∀ i ∈ I, ¬ Occurs E block G J (make i) := by
  simp only [Free, generated, Finset.forall_mem_image]

theorem free_union (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (L K : Finset (Pattern Kind Block)) :
    Free E block (L ∪ K) G J ↔ Free E block L G J ∧ Free E block K G J := by
  constructor
  · intro h
    exact ⟨fun P hP => h P (Finset.mem_union_left K hP),
      fun P hP => h P (Finset.mem_union_right L hP)⟩
  · rintro ⟨hL, hK⟩ P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact hL P hP
    · exact hK P hP

end TuranUniversality.StructuralThree.DecodedPatternFamilies
