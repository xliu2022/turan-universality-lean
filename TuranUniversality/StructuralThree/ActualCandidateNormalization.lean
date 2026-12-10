module

public import TuranUniversality.StructuralThree.ActualCandidateMass

/-!
# Exact retained mass before and after actual declaration normalization

For each singleton candidate class the normalized declared mass is its
original mass divided by the retained total.  These identities retain the
original coordinates and will transfer localization margins back to them.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ActualCandidateNormalization

open scoped BigOperators
open Weighted ActualCandidatePartition ActualDeclaredNormalization

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind]
  (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)

theorem declared_mass (A : Kind) (x : Data → ℝ) :
    (typePartition (kind E G)).mass (fun a => x a.val) A =
      ActualCandidateMass.mass E G (fun C => C = {A}) x := by
  simp only [TypePartition.mass, typePartition, Finset.sum_filter]
  exact ActualCandidateMass.declared_kind_eq A x

theorem normalized_mass (A : Kind) (x : Data → ℝ) (w : ℝ) :
    (typePartition (kind E G)).mass (AmbiguityDeletion.normalize (fun a => x a.val) w) A =
      ActualCandidateMass.mass E G (fun C => C = {A}) x / (1 - w) := by
  change (∑ a ∈ (typePartition (kind E G)).block A, x a.val / (1 - w)) = _
  rw [← Finset.sum_div]
  change (typePartition (kind E G)).mass (fun a => x a.val) A / (1 - w) = _
  rw [declared_mass]

omit [DecidableEq Roots] in
theorem retained_root (z : Roots → ℝ) (w : ℝ) (hw : w < 1) (r : Roots) :
    (1 - w) * AmbiguityDeletion.normalize z w r = z r := by
  unfold AmbiguityDeletion.normalize
  field_simp [ne_of_gt (sub_pos.mpr hw)]

theorem retained_mass (A : Kind) (x : Data → ℝ) (w : ℝ) (hw : w < 1) :
    (1 - w) * (typePartition (kind E G)).mass
      (AmbiguityDeletion.normalize (fun a => x a.val) w) A =
      ActualCandidateMass.mass E G (fun C => C = {A}) x := by
  rw [normalized_mass]
  field_simp [ne_of_gt (sub_pos.mpr hw)]

end TuranUniversality.StructuralThree.ActualCandidateNormalization
