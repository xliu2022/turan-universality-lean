module

public import TuranUniversality.StructuralThree.CylinderFiniteArray
public import TuranUniversality.StructuralThree.ClockedCompletedUpper

@[expose] public section

/-! # Fixed finite-array invariants of the actual accepting core

The carrier is the genuine accepting-history core together with one
neutral reservoir vertex.  Types and all seven symmetric recorded
incidences come from the actual saturated presentation.  Their type counts
and off-diagonal row degrees are independent of the phase choice.  The
identities transport to any bijective enumeration of heavy sample slots.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFiniteArray

open Weighted TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  CylinderPhysicalModel PhysicalIncidenceDegrees
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

universe u
variable (p : Parameters) {β : BinaryWord} (A : History p β)

abbrev Slot := Core A ⊕ Unit

def labeling := ClockedPhysicalCore.labeling (StatePadding.universalMachine p.padding)
  A.rows A.initial A.terminal A.steps

/-- The literal core and its unique added neutral point. -/
def presentation (phase : Bool) :=
  SaturatedReservoirExtension.presentation (ClockedCompletedUpper.presentation p A phase)
    (fun _ : Unit => StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))

def kind : Slot p A → p.PhysicalKinds :=
  Sum.elim (ClockedCompletedUpper.presentation p A false).kind
    (fun _ => StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))

def entry (phase : Bool) (e : Fin 7) (a b : Slot p A) : ℝ :=
  bit ((presentation p A phase).relation e).incidence a b

def degree (e : Fin 7) (k : p.PhysicalKinds) : ℝ :=
  CylinderFiniteArray.degree (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) e k

def kindCount (k : p.PhysicalKinds) : ℕ :=
  (Finset.univ.filter (fun a : Slot p A => kind p A a = k)).card

@[simp] theorem presentation_kind (phase : Bool) : (presentation p A phase).kind = kind p A := rfl

theorem presentation_eq_cylinder (phase : Bool) :
    presentation p A phase = CylinderFiniteArray.presentation (labeling p A) p.scalar p.modules
      phase ⟨∅,by simp⟩ := rfl

theorem entry_eq_cylinder (phase : Bool) (e : Fin 7) (a b : Slot p A) :
    entry p A phase e a b = CylinderFiniteArray.entry (labeling p A) phase e a b :=
  (CylinderFiniteArray.entry_eq_actual (labeling p A) p.scalar p.modules phase ⟨∅,by simp⟩ e a b).symm

theorem entry_symm (phase : Bool) (e : Fin 7) (a b : Slot p A) :
    entry p A phase e a b = entry p A phase e b a := bit_symm _ _ _

@[simp] theorem entry_diag (phase : Bool) (e : Fin 7) (a : Slot p A) : entry p A phase e a a = 0 := by
  rw [entry_eq_cylinder]
  exact CylinderFiniteArray.entry_diag (labeling p A) phase e a

theorem entry_boolean (phase : Bool) (e : Fin 7) (a b : Slot p A) :
    entry p A phase e a b = 0 ∨ entry p A phase e a b = 1 := by
  unfold entry bit
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem row_degree (phase : Bool) (e : Fin 7) (a : Slot p A) :
    (∑ b, entry p A phase e a b) = degree p e (kind p A a) := by
  simp_rw [entry_eq_cylinder]
  exact CylinderFiniteArray.row_degree (labeling p A) phase e a

/-- The local row-degree data contain no phase parameter. The time module
has center degree two; all other nonzero degree values are one. -/
theorem offdiagonal_row_degree (phase : Bool) (e : Fin 7) (a : Slot p A) :
    (∑ b ∈ Finset.univ.erase a, entry p A phase e a b) = degree p e (kind p A a) := by
  simp_rw [entry_eq_cylinder]
  exact CylinderFiniteArray.offdiagonal_row_degree (labeling p A) phase e a

theorem row_degrees_independent_phase (b c : Bool) (e : Fin 7) (a : Slot p A) :
    (∑ v ∈ Finset.univ.erase a, entry p A b e a v) =
      ∑ v ∈ Finset.univ.erase a, entry p A c e a v := by
  rw [offdiagonal_row_degree,offdiagonal_row_degree]

theorem kind_count (phase : Bool) (k : p.PhysicalKinds) :
    (Finset.univ.filter (fun a => (presentation p A phase).kind a = k)).card = kindCount p A k := rfl

theorem kind_counts_independent_phase (b c : Bool) (k : p.PhysicalKinds) :
    (Finset.univ.filter (fun a => (presentation p A b).kind a = k)).card =
      (Finset.univ.filter (fun a => (presentation p A c).kind a = k)).card := rfl

theorem kind_count_real (k : p.PhysicalKinds) :
    (∑ a : Slot p A, if kind p A a = k then (1 : ℝ) else 0) = kindCount p A k := by
  rw [← Finset.sum_filter]
  simp [kindCount]

theorem card_slot : Fintype.card (Slot p A) = Fintype.card (Core A) + 1 := by
  simp only [Slot,Fintype.card_sum,Fintype.card_unit]

variable {I : Type u} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem kind_count_equiv (f : I ≃ Slot p A) (k : p.PhysicalKinds) :
    (∑ i : I, if kind p A (f i) = k then (1 : ℝ) else 0) = kindCount p A k := by
  rw [f.sum_comp (fun a => if kind p A a = k then (1 : ℝ) else 0)]
  exact kind_count_real p A k

theorem offdiagonal_row_degree_equiv (f : I ≃ Slot p A) (phase : Bool) (e : Fin 7) (i : I) :
    (∑ j ∈ Finset.univ.erase i, entry p A phase e (f i) (f j)) = degree p e (kind p A (f i)) := by
  have hs := Finset.sum_erase_add Finset.univ (fun j => entry p A phase e (f i) (f j))
    (Finset.mem_univ i)
  rw [entry_diag,add_zero] at hs
  calc
    _ = ∑ j : I, entry p A phase e (f i) (f j) := hs
    _ = ∑ b : Slot p A, entry p A phase e (f i) b := f.sum_comp _
    _ = _ := row_degree p A phase e (f i)

theorem transported_invariants (f : I ≃ Slot p A) (phase : Bool)
    (t : I → p.PhysicalKinds) (R : Fin 7 → I → I → ℝ)
    (ht : ∀ i, t i = kind p A (f i))
    (hR : ∀ e i j, R e i j = entry p A phase e (f i) (f j)) :
    (∀ k, (∑ i : I, if t i = k then (1 : ℝ) else 0) = kindCount p A k) ∧
    (∀ e i, (∑ j ∈ Finset.univ.erase i, R e i j) = degree p e (t i)) := by
  constructor
  · intro k
    simp_rw [ht]
    exact kind_count_equiv p A f k
  · intro e i
    simp_rw [hR,ht]
    exact offdiagonal_row_degree_equiv p A f phase e i

end TuranUniversality.StructuralThree.ClockedFiniteArray
