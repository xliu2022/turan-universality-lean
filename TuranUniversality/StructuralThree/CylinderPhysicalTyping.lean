module

public import TuranUniversality.StructuralThree.CylinderPhysicalOscillation
public import TuranUniversality.StructuralThree.StructuralPhysicalTypes
public import TuranUniversality.StructuralThree.PhysicalScore

@[expose] public section

/-! # The fixed physical types on a completed labelled cylinder

A finite row labelling supplies only the actual local state and its
boundary flags. The matching and star domains are derived from these
flags and are exactly the domains of the fixed seven physical modules.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
variable (terminal initial seedFlag : State → Bool) (H W : ℕ) [NeZero W]

structure Labeling where
  state : Cell H W → State
  terminal_iff : ∀ c, terminal (state c) = true ↔ c.1 = Fin.last H
  initial_iff : ∀ c, initial (state c) = true ↔ c.1 = 0
  seed_iff : ∀ c, seedFlag (state c) = true ↔ c.1 = 0 ∧ c.2 = 0

variable {terminal initial seedFlag H W}

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)

omit [Fintype State] [DecidableEq State] in
theorem nonterminal_iff (c : Cell H W) : terminal (L.state c) = false ↔ c.1.val < H := by
  have h := L.terminal_iff c
  have hv : c.1 = Fin.last H ↔ c.1.val = H :=
    ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
  rw [hv] at h
  constructor
  · intro he
    have hn : c.1.val ≠ H := by intro hv; have ht := h.mpr hv; simp [he] at ht
    omega
  · intro hv
    cases he : terminal (L.state c) with
    | false => rfl
    | true => have ht := h.mp he; omega

omit [Fintype State] [DecidableEq State] in
theorem noninitial_iff (c : Cell H W) : initial (L.state c) = false ↔ 0 < c.1.val := by
  have h := L.initial_iff c
  have hv : c.1 = 0 ↔ c.1.val = 0 :=
    ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
  rw [hv] at h
  constructor
  · intro he
    have hn : c.1.val ≠ 0 := by intro hv; have ht := h.mpr hv; simp [he] at ht
    omega
  · intro hv
    cases he : initial (L.state c) with
    | false => rfl
    | true => have ht := h.mp he; omega

omit [Fintype State] [DecidableEq State] in
theorem before_nonterminal (c : Event H W) : terminal (L.state (before c)) = false :=
  (L.nonterminal_iff (before c)).mpr c.1.isLt

def kind : Vertex H W → StructuralPhysicalTypes.Kind State terminal
  | .inl c => StructuralPhysicalTypes.master terminal (L.state c)
  | .inr (.inl c) => StructuralPhysicalTypes.horizontal terminal (L.state c)
  | .inr (.inr (.inl c)) => StructuralPhysicalTypes.output terminal
      ⟨L.state (before c), L.before_nonterminal c⟩
  | .inr (.inr (.inr i)) => if i = 0 then StructuralPhysicalTypes.payload terminal
      else StructuralPhysicalTypes.phase terminal

theorem master_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.masters terminal) =
      image (@master H W) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.masters, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, master]
  split_ifs <;> simp

theorem horizontal_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.horizontals terminal) =
      image (@horizontal H W) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.horizontals, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, horizontal]
  split_ifs <;> simp

theorem output_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.outputs terminal) =
      image (@output H W) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.outputs, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, output]
  · exact L.before_nonterminal c
  · split_ifs <;> simp

omit [NeZero W] in
theorem exists_before (c : Cell H W) : (∃ e : Event H W, before e = c) ↔ c.1.val < H := by
  constructor
  · rintro ⟨e, rfl⟩
    exact e.1.isLt
  · intro h
    exact ⟨(⟨c.1.val, h⟩, c.2), Prod.ext (Fin.ext rfl) rfl⟩

omit [NeZero W] in
theorem exists_after (c : Cell H W) : (∃ e : Event H W, after e = c) ↔ 0 < c.1.val := by
  constructor
  · rintro ⟨e, rfl⟩
    exact Nat.zero_lt_succ _
  · intro h
    refine ⟨(⟨c.1.val - 1, by omega⟩, c.2), Prod.ext (Fin.ext ?_) rfl⟩
    change c.1.val - 1 + 1 = c.1.val
    omega

theorem nonterminal_master_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.nonterminalMasters terminal) =
      image (fun e : Event H W => master (before e)) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.nonterminalMasters, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, master, Subtype.exists]
  · simpa only [Prod.exists] using (L.nonterminal_iff c).trans (exists_before c).symm
  · split_ifs <;> simp

theorem time_horizontal_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.timeHorizontals terminal) =
      image (fun e : Event H W => horizontal (before e)) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.timeHorizontals, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, horizontal, Subtype.exists]
  · simpa only [Prod.exists] using (L.nonterminal_iff c).trans (exists_before c).symm
  · split_ifs <;> simp

theorem time_center_domain :
    verticesOfTypes (typePartition L.kind) (StructuralPhysicalTypes.timeCenters terminal initial) =
      image (fun e : Event H W => master (after e)) := by
  ext v
  rcases v with c | c | c | i <;>
    simp [verticesOfTypes, typePartition, StructuralPhysicalTypes.timeCenters, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, master]
  · simpa only [Prod.exists] using (L.noninitial_iff c).trans (exists_after c).symm
  · split_ifs <;> simp

theorem phase_source_domain :
    verticesOfTypes (typePartition L.kind)
      (insert (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.seeds terminal initial seedFlag)) =
      image (@phaseSource H W _) := by
  ext v
  have hm : v ∈ verticesOfTypes (typePartition L.kind)
      (insert (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.seeds terminal initial seedFlag)) ↔
      L.kind v ∈ insert (StructuralPhysicalTypes.payload terminal)
        (StructuralPhysicalTypes.seeds terminal initial seedFlag) := by
    simp [verticesOfTypes, typePartition]
  rw [hm]
  rcases v with c | c | c | i
  · simp [StructuralPhysicalTypes.seeds, kind, StructuralPhysicalTypes.master,
      StructuralPhysicalTypes.payload, L.initial_iff, L.seed_iff, image, phaseSource,
      payload, seed, master, Fin.exists_fin_two]
    exact ⟨fun h => Prod.ext h.1.symm h.2.symm,
      fun h => ⟨congrArg Prod.fst h.symm, congrArg Prod.snd h.symm⟩⟩
  · simp [StructuralPhysicalTypes.seeds, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal, StructuralPhysicalTypes.payload,
      image, phaseSource, payload, seed, master, Fin.exists_fin_two]
  · simp [StructuralPhysicalTypes.seeds, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload,
      image, phaseSource, payload, seed, master, Fin.exists_fin_two]
  · fin_cases i <;> simp [StructuralPhysicalTypes.seeds, kind,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.payload, StructuralPhysicalTypes.phase,
      image, phaseSource, payload, seed, master, Fin.exists_fin_two]

theorem phase_port_domain :
    verticesOfTypes (typePartition L.kind) {StructuralPhysicalTypes.phase terminal} =
      image (@phasePort H W) := by
  ext v
  rcases v with c | c | c | i
  · simp [verticesOfTypes, typePartition, kind, StructuralPhysicalTypes.master,
      StructuralPhysicalTypes.phase, image, phasePort]
  · simp [verticesOfTypes, typePartition, kind, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.phase, image, phasePort]
  · simp [verticesOfTypes, typePartition, kind, StructuralPhysicalTypes.output,
      StructuralPhysicalTypes.phase, image, phasePort]
  · fin_cases i <;> simp [verticesOfTypes, typePartition, kind, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.phase, image, phasePort]

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
