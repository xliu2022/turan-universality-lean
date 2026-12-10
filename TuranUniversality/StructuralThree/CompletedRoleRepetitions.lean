module

public import TuranUniversality.StructuralThree.CompletedRolePattern
public import TuranUniversality.StructuralThree.RoleTemplateGraph

@[expose] public section

/-! # Only reservoir roles can repeat in a completed outer edge

This is read from the actual three-slot graph used to define the pattern.
Every root and every core coordinate has a singleton realization fiber.
-/

namespace TuranUniversality.StructuralThree.CompletedRolePattern

open Weighted CompletedProfile
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Roots Data Kinds Modules Components V : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [Fintype Modules] [DecidableEq Modules]
  [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def reservoirRoles : Finset (Coord Roots Data Kinds) :=
  Finset.univ.image (fun k : Kinds => Sum.inr (Sum.inr k))

omit [Fintype Roots] [Fintype Data] in
@[simp] theorem reservoirRoles_mem (k : Kinds) :
    (Sum.inr (Sum.inr k) : Coord Roots Data Kinds) ∈ reservoirRoles := by
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩

omit [Fintype Roots] [Fintype Data] in
@[simp] theorem root_not_reservoirRoles (r : Roots) :
    (Sum.inl r : Coord Roots Data Kinds) ∉ reservoirRoles := by
  simp [reservoirRoles]

omit [Fintype Roots] [Fintype Data] in
@[simp] theorem core_not_reservoirRoles (d : Data) :
    (Sum.inr (Sum.inl d) : Coord Roots Data Kinds) ∉ reservoirRoles := by
  simp [reservoirRoles]

omit [Fintype Roots] [Fintype Data] in
theorem singleton_role_fiber (r : Coord Roots Data Kinds) (hr : r ∉ reservoirRoles)
    (a b : Actual Roots Data Kinds V) (ha : role a = r) (hb : role b = r) : a = b := by
  rcases r with r | (d | k)
  · rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      simp_all [role]
  · rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
      simp_all [role]
  · exact False.elim (hr (reservoirRoles_mem k))

omit [Fintype Modules] [DecidableEq Modules] in
/-- The repeatable-role condition for the literal completed pattern,
with no saturation or approximate-template hypothesis added. -/
theorem pattern_repeatOnly (P : SaturatedPresentation S Data Components) :
    RoleTemplateGraph.RepeatOnly (pattern P) reservoirRoles := by
  intro m hm r hr
  obtain ⟨e,_he,rfl⟩ := Finset.mem_image.mp hm
  rw [Multiset.count_map,← Finset.filter_val]
  change (e.filter (fun a => r = role a)).card ≤ 1
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact singleton_role_fiber r hr a b (Finset.mem_filter.mp ha).2.symm (Finset.mem_filter.mp hb).2.symm

end TuranUniversality.StructuralThree.CompletedRolePattern
