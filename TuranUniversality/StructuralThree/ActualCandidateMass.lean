module

public import TuranUniversality.StructuralThree.ActualDeclaredNormalization
public import TuranUniversality.StructuralThree.OrdinaryDecoratedSupport
public import TuranUniversality.StructuralThree.DecodedPatternOperations

/-!
# Masses of the actual, fixed candidate classes

These classes use the full candidate set in the original graph.  Both
normalization and restriction to positive support preserve their mass.
The same finite vertex class can therefore be averaged through a finite
reduction law without choosing a declaration at an ambiguous vertex.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualCandidateMass

open scoped BigOperators
open RootedGraphSplit ActualCandidatePartition ActualDeclaredNormalization

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]
  (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
  (Q : Finset Kind → Prop) [DecidablePred Q]

noncomputable def dataClass : Finset Data :=
  Finset.univ.filter fun a => Q (GuardedRootCode.candidates E G a)

noncomputable def vertexClass : Finset (Roots ⊕ Data) :=
  (dataClass E G Q).image Sum.inr

noncomputable def mass (x : Data → ℝ) : ℝ :=
  ∑ a ∈ dataClass E G Q, x a

omit [Fintype Roots] in
theorem mass_eq_sum (x : Data → ℝ) :
    mass E G Q x = ∑ a, if Q (GuardedRootCode.candidates E G a) then x a else 0 := by
  simp only [mass, dataClass, Finset.sum_filter]

omit [Fintype Roots] in
theorem vertex_sum (x : Roots ⊕ Data → ℝ) :
    (∑ a ∈ vertexClass E G Q, x a) = mass E G Q (fun a => x (.inr a)) := by
  unfold vertexClass mass
  exact Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)

omit [Fintype Roots] in
theorem mass_nonneg (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) : 0 ≤ mass E G Q x :=
  Finset.sum_nonneg fun a _ => hx a

theorem mass_le_one (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    mass E G Q (fun a => x (.inr a)) ≤ 1 := by
  rw [← vertex_sum]
  calc
    _ ≤ ∑ a, x a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => hx.1 a)
    _ = 1 := hx.2

theorem normalize (block : Roots → Block) (x : Data → ℝ) :
    mass E (DecodedPatternOperations.normalize E block G) Q x = mass E G Q x := by
  simp only [mass, dataClass, DecodedPatternOperations.candidates_normalize]

omit [Fintype Roots] in
theorem outer (x : Data → ℝ) : mass E (RootedGraphSplit.outer G) Q x = mass E G Q x := by
  simp only [mass, dataClass, RootedDataRestriction.candidates_outer]

theorem restriction (S : Finset Data) (x : Data → ℝ)
    (hzero : ∀ a, a ∉ S → x a = 0) :
    mass E (RootedDataRestriction.graph G S) Q (fun a => x a.val) = mass E G Q x := by
  simp only [mass_eq_sum, RootedDataRestriction.candidates]
  apply RootedDataRestriction.mass S (fun a => if Q (GuardedRootCode.candidates E G a) then x a else 0)
  intro a ha
  split_ifs
  · exact hzero a ha
  · rfl

variable {E G Q}

omit [Fintype Roots] in
theorem ambiguous_eq (x : Data → ℝ) :
    ambiguousMass E G x = mass E G (fun C => C.card ≠ 1) x := by
  unfold ambiguousMass mass dataClass
  exact (Finset.sum_subtype _ (by simp) x).symm

omit [Fintype Roots] in
theorem declared_kind_eq (A : Kind) (x : Data → ℝ) :
    (∑ a : Declared E G, if kind E G a = A then x a.val else 0) =
      mass E G (fun C => C = {A}) x := by
  let f : Data → ℝ := fun a => if GuardedRootCode.candidates E G a = {A} then x a else 0
  have hf : ∀ a : Declared E G, f a.val = if kind E G a = A then x a.val else 0 := by
    intro a
    simp only [f, candidates_declared E G a, Finset.singleton_inj]
  calc
    _ = ∑ a : Declared E G, f a.val := Finset.sum_congr rfl (fun a _ => (hf a).symm)
    _ = ∑ a : Data, f a := by
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro a ha
        have hn : GuardedRootCode.candidates E G a ≠ {A} := by
          intro heq
          apply ha
          exact ⟨⟨a, by rw [heq, Finset.card_singleton]⟩, rfl⟩
        simp only [f, hn, ite_false]
      · intro a
        rfl
    _ = _ := (mass_eq_sum E G (fun C => C = {A}) x).symm

variable {n : ℕ} {P : RGraph (Fin n) 3} {payload : Kind} {block : Roots → Block}
  {L : Finset (DecodedGuardedPatterns.Pattern Kind Block)}

theorem support (R : OrdinaryDecoratedReduction.Result (Data := Data) P E payload block L)
    (Q : Finset Kind → Prop) [DecidablePred Q] :
    mass E (OrdinaryDecoratedSupport.graph R) Q (OrdinaryDecoratedSupport.dataWeight R) =
      mass E R.outerGraph Q (fun a => R.terminal.weights (.inr a)) :=
  restriction E R.outerGraph Q _ _ R.terminal.weights_zero_off_support

theorem support_ambiguous (R : OrdinaryDecoratedReduction.Result (Data := Data) P E payload block L) :
    ambiguousMass E (OrdinaryDecoratedSupport.graph R) (OrdinaryDecoratedSupport.dataWeight R) =
      ambiguousMass E R.outerGraph (fun a => R.terminal.weights (.inr a)) := by
  rw [ambiguous_eq, ambiguous_eq]
  exact support R _

end TuranUniversality.StructuralThree.ActualCandidateMass
