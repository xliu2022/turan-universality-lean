module

public import TuranUniversality.StructuralThree.GuardedRootCode
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

/-! # The actual singleton/ambiguous candidate partition

The partition is computed from the graph's full candidate sets. A type is
chosen only on a singleton fiber, where it is uniquely determined.
-/

namespace TuranUniversality.StructuralThree.ActualCandidatePartition

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind] [DecidableEq Kind]
  (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)

abbrev Declared := {d : Data // (GuardedRootCode.candidates E G d).card = 1}

abbrev Ambiguous := {d : Data // (GuardedRootCode.candidates E G d).card ≠ 1}

noncomputable def kind (d : Declared E G) : Kind :=
  (Finset.card_eq_one.mp d.property).choose

theorem candidates_declared (d : Declared E G) :
    GuardedRootCode.candidates E G d.val = {kind E G d} :=
  (Finset.card_eq_one.mp d.property).choose_spec

theorem candidates_ambiguous
    (hlegal : ∀ d, (GuardedRootCode.candidates E G d).Nonempty) (d : Ambiguous E G) :
    2 ≤ (GuardedRootCode.candidates E G d.val).card := by
  have hp := Finset.card_pos.mpr (hlegal d.val)
  have hn := d.property
  omega

noncomputable def equiv : Declared E G ⊕ Ambiguous E G ≃ Data :=
  Equiv.sumCompl (fun d => (GuardedRootCode.candidates E G d).card = 1)

@[simp] theorem equiv_inl (d : Declared E G) : equiv E G (Sum.inl d) = d.val := rfl

@[simp] theorem equiv_inr (d : Ambiguous E G) : equiv E G (Sum.inr d) = d.val := rfl

end TuranUniversality.StructuralThree.ActualCandidatePartition
