module

public import TuranUniversality.StructuralThree.PhysicalIncidenceDegrees
public import TuranUniversality.StructuralThree.SaturatedReservoirExtension

@[expose] public section

/-! # The actual finite core and neutral incidence array

The seven array entries are the symmetric recorded incidences, not the
completed same-side or outside baseline links.  The rows of this actual
array have degrees determined solely by the physical type and its encoded
boundary flags.  Both phase choices have the same degree and type data.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderFiniteArray

open Weighted CompletedPhysicalRelations CylinderPhysicalModel CylinderPhysicalTyping
  PhysicalIncidenceDegrees
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

/-- The unique neutral slot is separate from the payload, which is an
actual vertex of the core. -/
abbrev Slot (H W : ℕ) := Vertex H W ⊕ Unit

def degree (terminal initial seedFlag : State → Bool) (e : Fin 7)
    (k : StructuralPhysicalTypes.Kind State terminal) : ℝ :=
  (if k ∈ (StructuralPhysicalTypes.modules terminal initial seedFlag e).leftTypes then
    if e = 3 then 2 else 1 else 0) +
  (if k ∈ (StructuralPhysicalTypes.modules terminal initial seedFlag e).rightTypes then 1 else 0)

theorem degree_neutral (terminal initial seedFlag : State → Bool) (e : Fin 7) :
    degree terminal initial seedFlag e (StructuralPhysicalTypes.neutral terminal) = 0 := by
  fin_cases e <;> simp [degree,StructuralPhysicalTypes.modules,StructuralPhysicalTypes.masters,
    StructuralPhysicalTypes.horizontals,StructuralPhysicalTypes.nonterminalMasters,
    StructuralPhysicalTypes.timeCenters,StructuralPhysicalTypes.timeHorizontals,
    StructuralPhysicalTypes.outputs,StructuralPhysicalTypes.seeds,StructuralPhysicalTypes.neutral,
    StructuralPhysicalTypes.master,StructuralPhysicalTypes.horizontal,StructuralPhysicalTypes.output,
    StructuralPhysicalTypes.payload,StructuralPhysicalTypes.phase]

variable (L : Labeling terminal initial seedFlag H W)

theorem relation_degree_domain (phase : Bool) (e : Fin 7) (a : Vertex H W) :
    (∑ b, bit (L.relation phase e).incidence a b) =
      (if a ∈ leftDomain e then if e = 3 then 2 else 1 else 0) +
      (if a ∈ rightDomain e then 1 else 0) := by
  rw [L.relation_incidence]
  fin_cases e
  · simpa [leftDomain,rightDomain,Jc] using
      complete_matching_degree master horizontal master_injective horizontal_injective
        (fun _ _ => by simp [master,horizontal]) a
  · have hr := complete_matching_degree horizontal (fun c : Cell H W => master (next c))
      horizontal_injective (master_injective.comp next_injective)
      (fun _ _ => by simp [horizontal,master]) a
    simpa [leftDomain,rightDomain,Rc,Labeling.next_master_image] using hr
  · simpa [leftDomain,rightDomain,Kc] using
      complete_matching_degree (fun c : Event H W => master (before c)) output
        (master_injective.comp before_injective) output_injective
        (fun _ _ => by simp [master,output]) a
  · simpa [leftDomain,rightDomain,CylinderPhysicalModel.time] using
      timeStars_degree (fun c : Event H W => master (after c))
        (fun c => horizontal (before c)) output
        (master_injective.comp after_injective) (horizontal_injective.comp before_injective)
        output_injective (fun _ _ => by simp [master,horizontal])
        (fun _ _ => by simp [master,output]) (fun _ _ => by simp [horizontal,output]) a
  · simpa [leftDomain,rightDomain,J] using
      complete_matching_degree phaseSource phasePort phaseSource_injective phasePort_injective
        (fun i j => by fin_cases i <;> fin_cases j <;> simp [phaseSource,payload,seed,master,phasePort]) a
  · have hr := complete_matching_degree phaseSource (fun i : Fin 2 => phasePort (i+1))
      phaseSource_injective (phasePort_injective.comp (fun _ _ h => add_right_cancel h))
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [phaseSource,payload,seed,master,phasePort]) a
    simpa [leftDomain,rightDomain,F,Labeling.alternate_phase_image] using hr
  · cases phase
    · simpa [leftDomain,rightDomain,J] using
        complete_matching_degree phaseSource phasePort phaseSource_injective phasePort_injective
          (fun i j => by fin_cases i <;> fin_cases j <;> simp [phaseSource,payload,seed,master,phasePort]) a
    · have hr := complete_matching_degree phaseSource (fun i : Fin 2 => phasePort (i+1))
        phaseSource_injective (phasePort_injective.comp (fun _ _ h => add_right_cancel h))
        (fun i j => by fin_cases i <;> fin_cases j <;> simp [phaseSource,payload,seed,master,phasePort]) a
      simpa [leftDomain,rightDomain,F,Labeling.alternate_phase_image] using hr

theorem relation_degree (phase : Bool) (e : Fin 7) (a : Vertex H W) :
    (∑ b, bit (L.relation phase e).incidence a b) = degree terminal initial seedFlag e (L.kind a) := by
  have hl : a ∈ leftDomain e ↔
      L.kind a ∈ (StructuralPhysicalTypes.modules terminal initial seedFlag e).leftTypes := by
    rw [← L.left_domain e]
    simp [ModuleData.leftVertices]
  have hr : a ∈ rightDomain e ↔
      L.kind a ∈ (StructuralPhysicalTypes.modules terminal initial seedFlag e).rightTypes := by
    rw [← L.right_domain e]
    simp [ModuleData.rightVertices]
  rw [relation_degree_domain L phase e a]
  simp only [degree,hl,hr]

def kind : Slot H W → StructuralPhysicalTypes.Kind State terminal :=
  Sum.elim L.kind (fun _ => StructuralPhysicalTypes.neutral terminal)

def entry (phase : Bool) (e : Fin 7) : Slot H W → Slot H W → ℝ
  | .inl a, .inl b => bit (L.relation phase e).incidence a b
  | _, _ => 0

theorem entry_symm (phase : Bool) (e : Fin 7) (a b : Slot H W) :
    entry L phase e a b = entry L phase e b a := by
  cases a <;> cases b <;> simp only [entry]
  exact bit_symm _ _ _

theorem entry_diag (phase : Bool) (e : Fin 7) (a : Slot H W) : entry L phase e a a = 0 := by
  cases a with
  | inl a =>
      exact bit_diag _ _ ((StructuralPhysicalTypes.modules terminal initial seedFlag e).disjoint_left_right
        (typePartition L.kind)) _ (L.relation phase e).incidence_subset a
  | inr _ => rfl

theorem row_degree (phase : Bool) (e : Fin 7) (a : Slot H W) :
    (∑ b, entry L phase e a b) = degree terminal initial seedFlag e (kind L a) := by
  cases a with
  | inl a =>
      simpa only [Fintype.sum_sum_type,entry,Finset.sum_const_zero,add_zero,kind,Sum.elim_inl] using
        relation_degree L phase e a
  | inr _ => simp [entry,kind,degree_neutral]

theorem offdiagonal_row_degree (phase : Bool) (e : Fin 7) (a : Slot H W) :
    (∑ b ∈ Finset.univ.erase a, entry L phase e a b) =
      degree terminal initial seedFlag e (kind L a) := by
  have hs := Finset.sum_erase_add Finset.univ (entry L phase e a) (Finset.mem_univ a)
  rw [entry_diag,add_zero] at hs
  exact hs.trans (row_degree L phase e a)

def kindCount (k : StructuralPhysicalTypes.Kind State terminal) : ℕ :=
  (Finset.univ.filter (fun a : Slot H W => kind L a = k)).card

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
  (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)

def presentation (phase : Bool) (J : RGraph (Vertex H W) 3) :=
  SaturatedReservoirExtension.presentation (L.presentation S hmodules phase J)
    (fun _ : Unit => StructuralPhysicalTypes.neutral terminal)

@[simp] theorem presentation_kind (phase : Bool) (J : RGraph (Vertex H W) 3) :
    (presentation L S hmodules phase J).kind = kind L := rfl

theorem presentation_kind_count (phase : Bool) (J : RGraph (Vertex H W) 3)
    (k : StructuralPhysicalTypes.Kind State terminal) :
    (Finset.univ.filter (fun a => (presentation L S hmodules phase J).kind a = k)).card =
      kindCount L k := rfl

/-- Every entry is exactly the symmetric recorded incidence of the actual
canonical core with the one real neutral reservoir vertex. -/
theorem entry_eq_actual (phase : Bool) (J : RGraph (Vertex H W) 3)
    (e : Fin 7) (a b : Slot H W) :
    entry L phase e a b = bit ((presentation L S hmodules phase J).relation e).incidence a b := by
  have hinc (a b : Slot H W) :
      (a,b) ∈ ((presentation L S hmodules phase J).relation e).incidence ↔
      ∃ x y : Vertex H W, a = .inl x ∧ b = .inl y ∧ (x,y) ∈ (L.relation phase e).incidence := by
    simpa only [presentation,L.presentation_incidence] using
      SaturatedReservoirExtension.incidence_iff (L.presentation S hmodules phase J)
        (fun _ : Unit => StructuralPhysicalTypes.neutral terminal) e a b
  cases a <;> cases b <;> simp [entry,bit,Related,hinc]

theorem actual_offdiagonal_row_degree (phase : Bool) (J : RGraph (Vertex H W) 3)
    (e : Fin 7) (a : Slot H W) :
    (∑ b ∈ Finset.univ.erase a,
      bit ((presentation L S hmodules phase J).relation e).incidence a b) =
      degree terminal initial seedFlag e ((presentation L S hmodules phase J).kind a) := by
  simp_rw [← entry_eq_actual L S hmodules phase J]
  exact offdiagonal_row_degree L phase e a

end TuranUniversality.StructuralThree.CylinderFiniteArray
