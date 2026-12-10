module

public import TuranUniversality.StructuralThree.MarkedCyclePairings

@[expose] public section

/-! # The marked pairs are actual cyclic-distance-two chords

The bounded-degree background graph used in completion is related here
to the real union of the first two matchings. A background edge is
exactly a pair of distinct vertices with a common neighbor in that cycle.
-/

namespace TuranUniversality.StructuralThree.CycleChordSemantics

open Weighted Construction AlternatingCyclePairings AlternatingCycleHamiltonian
open MarkedCyclePairings

@[simp] theorem distanceTwo_left (n : ℕ) [NeZero n] (a b : Fin n) :
    (distanceTwo n).Adj (Sum.inl a) (Sum.inl b) ↔
      a≠b ∧ (a+1=b ∨ b+1=a) := by
  simp [distanceTwo,permutationGraph]

@[simp] theorem distanceTwo_right (n : ℕ) [NeZero n] (a b : Fin n) :
    (distanceTwo n).Adj (Sum.inr a) (Sum.inr b) ↔
      a≠b ∧ (a+1=b ∨ b+1=a) := by
  simp [distanceTwo,permutationGraph]

@[simp] theorem cycle_left_right (n : ℕ) [NeZero n] (a b : Fin n) :
    (cycleUnion n).Adj (Sum.inl a) (Sum.inr b) ↔ a=b ∨ a+1=b := by
  simp [cycleUnion]

@[simp] theorem cycle_right_left (n : ℕ) [NeZero n] (a b : Fin n) :
    (cycleUnion n).Adj (Sum.inr a) (Sum.inl b) ↔ b=a ∨ b+1=a := by
  rw [(cycleUnion n).adj_comm,cycle_left_right]

@[simp] theorem cycle_left_left (n : ℕ) [NeZero n] (a b : Fin n) :
    ¬ (cycleUnion n).Adj (Sum.inl a) (Sum.inl b) := by simp [cycleUnion]

@[simp] theorem cycle_right_right (n : ℕ) [NeZero n] (a b : Fin n) :
    ¬ (cycleUnion n).Adj (Sum.inr a) (Sum.inr b) := by simp [cycleUnion]

theorem distanceTwo_iff (n : ℕ) [NeZero n] (a b : Fin n ⊕ Fin n) :
    (distanceTwo n).Adj a b ↔ a≠b ∧
      ∃ c, (cycleUnion n).Adj a c ∧ (cycleUnion n).Adj c b := by
  cases a with
  | inl a =>
    cases b with
    | inr b =>
      simp [Sum.exists]
    | inl b =>
      simp only [distanceTwo_left,ne_eq,Sum.inl.injEq,Sum.exists,
        cycle_left_left,false_and,exists_false,cycle_left_right,cycle_right_left,false_or]
      constructor
      · rintro ⟨hne,h | h⟩
        · exact ⟨hne,b,Or.inr h,Or.inl rfl⟩
        · exact ⟨hne,a,Or.inl rfl,Or.inr h⟩
      · rintro ⟨hne,c,ha,hb⟩
        refine ⟨hne,?_⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact False.elim (hne (ha.trans hb.symm))
        · exact Or.inr (hb.trans ha.symm)
        · exact Or.inl (ha.trans hb.symm)
        · exact False.elim (hne (add_right_cancel (ha.trans hb.symm)))
  | inr a =>
    cases b with
    | inl b =>
      have hcross := distanceTwo_cross n b a
      rw [(distanceTwo n).adj_comm]
      simp [hcross,Sum.exists]
    | inr b =>
      simp only [distanceTwo_right,ne_eq,Sum.inr.injEq,Sum.exists,
        cycle_right_right,and_false,exists_false,cycle_left_right,cycle_right_left,or_false]
      constructor
      · rintro ⟨hne,h | h⟩
        · exact ⟨hne,a,Or.inl rfl,Or.inr h⟩
        · exact ⟨hne,b,Or.inr h,Or.inl rfl⟩
      · rintro ⟨hne,c,ha,hb⟩
        refine ⟨hne,?_⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact False.elim (hne (ha.symm.trans hb))
        · exact Or.inl ((congrArg (fun z : Fin n => z+1) ha).symm.trans hb)
        · exact Or.inr ((congrArg (fun z : Fin n => z+1) hb).symm.trans ha)
        · exact False.elim (hne (ha.symm.trans hb))

end TuranUniversality.StructuralThree.CycleChordSemantics
