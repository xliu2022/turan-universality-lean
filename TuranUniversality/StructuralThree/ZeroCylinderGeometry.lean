module

public import TuranUniversality.StructuralThree.FiniteCausalCylinder

@[expose] public section

/-! # Exact weights and component closure on actual finite cylinders

Matching injectivity and the initial/terminal domain exclusions make a
completed cylinder the entire undirected horizontal/time component.
Unit horizontal equations and gain-two time equations determine every
cell weight from the first cell; they are not additional geometric data.
-/

namespace TuranUniversality.StructuralThree.ZeroCylinderGeometry

open scoped BigOperators
open Weighted FiniteHorizontalCycles FiniteCausalCylinder CommutingHorizontalRows

universe u
variable {Data : Type u} [DecidableEq Data] {U A B : Finset Data}
  {H : PartialMatching U U} {V : PartialMatching A B}
  {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)

def vertices : Finset Data := Finset.univ.biUnion fun t => (C.row t).vertices

theorem mem_vertices (z : Data) : z ∈ vertices C ↔ ∃ t, z ∈ (C.row t).vertices := by
  simp [vertices]

theorem start_mem : a ∈ vertices C := by
  apply (mem_vertices C a).mpr
  exact ⟨0,Finset.mem_image.mpr
    ⟨0,Finset.mem_range.mpr (C.row 0).positive,(C.row 0).start_eq.trans C.first⟩⟩

theorem horizontal_closed {z y : Data} (hz : z ∈ vertices C) (hzy : (z,y) ∈ H.pairs) :
    y ∈ vertices C := by
  obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
  exact (mem_vertices C y).mpr ⟨t,(C.row t).outgoing_closed ht hzy⟩

theorem horizontal_reverse_closed {z y : Data} (hz : z ∈ vertices C)
    (hyz : (y,z) ∈ H.pairs) : y ∈ vertices C := by
  obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
  exact (mem_vertices C y).mpr ⟨t,(C.row t).incoming_closed ht hyz⟩

theorem vertical_closed
    (hlast : ∀ i, (C.row (Fin.last C.height)).vertex i ∉ A)
    {z y : Data} (hz : z ∈ vertices C) (hzy : (z,y) ∈ V.pairs) : y ∈ vertices C := by
  obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  have hlt : t.val < C.height := by
    by_contra hn
    have heq : t = Fin.last C.height := Fin.ext (by
      change t.val = C.height
      have := t.isLt
      omega)
    have hm : (C.row t).vertex i ∈ A := V.left_mem _ hzy
    rw [heq] at hm
    exact hlast i hm
  let q : Fin C.height := ⟨t.val,hlt⟩
  have hqt : q.castSucc = t := rfl
  have hv := C.vertical q i
  rw [hqt] at hv
  have hy : y = (C.row q.succ).vertex i := congrArg Prod.snd (V.left_injective hzy hv rfl)
  rw [hy]
  apply (mem_vertices C _).mpr
  refine ⟨q.succ, Finset.mem_image.mpr ⟨i,?_,rfl⟩⟩
  simpa only [C.width_eq] using hi

theorem vertical_reverse_closed
    (hfirst : ∀ i, (C.row 0).vertex i ∉ B)
    {z y : Data} (hz : z ∈ vertices C) (hyz : (y,z) ∈ V.pairs) : y ∈ vertices C := by
  obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  have hpos : 0 < t.val := by
    by_contra hn
    have heq : t = 0 := Fin.ext (by change t.val = 0; omega)
    have hm : (C.row t).vertex i ∈ B := V.right_mem _ hyz
    rw [heq] at hm
    exact hfirst i hm
  let q : Fin C.height := ⟨t.val-1, by have := t.isLt; omega⟩
  have hqt : q.succ = t := Fin.ext (by dsimp [q]; omega)
  have hv := C.vertical q i
  rw [hqt] at hv
  have hy : y = (C.row q.castSucc).vertex i := congrArg Prod.fst (V.right_injective hyz hv rfl)
  rw [hy]
  apply (mem_vertices C _).mpr
  refine ⟨q.castSucc, Finset.mem_image.mpr ⟨i,?_,rfl⟩⟩
  simpa only [C.width_eq] using hi

/-- The undirected actual master relation includes both directions of
time when discussing a connected component. -/
def Neighbor (z y : Data) : Prop :=
  (z,y) ∈ H.pairs ∨ (y,z) ∈ H.pairs ∨ (z,y) ∈ V.pairs ∨ (y,z) ∈ V.pairs

def Connected (z y : Data) : Prop := Relation.ReflTransGen (Neighbor (H := H) (V := V)) z y

omit [DecidableEq Data] in
theorem connected_symm {z y : Data} (h : Connected (H := H) (V := V) z y) :
    Connected (H := H) (V := V) y z := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    apply ih.head
    rcases hstep with hh | hh | hv | hv
    · exact Or.inr (Or.inl hh)
    · exact Or.inl hh
    · exact Or.inr (Or.inr (Or.inr hv))
    · exact Or.inr (Or.inr (Or.inl hv))

theorem component_iff
    (hfirst : ∀ i, (C.row 0).vertex i ∉ B)
    (hlast : ∀ i, (C.row (Fin.last C.height)).vertex i ∉ A) (z : Data) :
    Connected (H := H) (V := V) a z ↔ z ∈ vertices C := by
  constructor
  · intro hz
    induction hz with
    | refl => exact start_mem C
    | tail _ hstep ih =>
      rcases hstep with hh | hh | hv | hv
      · exact horizontal_closed C ih hh
      · exact horizontal_reverse_closed C ih hh
      · exact vertical_closed C hlast ih hv
      · exact vertical_reverse_closed C hfirst ih hv
  · intro hz
    obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
    have hsp := C.spine_reachable 0 t (Fin.zero_le _)
    rw [C.first] at hsp
    have hr := (row_reachable (V := V) (C.row t) ht).1
    apply Relation.ReflTransGen.mono (fun _ _ h => ?_) a z (hsp.trans hr)
    rcases h with hh | hh | hv
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl hv))

omit [DecidableEq Data] in
/-- The exact gain profile is forced on every numbered cell, even for
signed weights. -/
theorem weight_eq (x : Data → ℝ)
    (hH : ∀ z y, (z,y) ∈ H.pairs → x z = x y)
    (hV : ∀ z y, (z,y) ∈ V.pairs → x y = 2*x z)
    (t : Fin (C.height+1)) (i : ℕ) :
    x ((C.row t).vertex i) = (2:ℝ)^t.val * x a := by
  have hsp (s : Fin (C.height+1)) : x (C.spine s) = (2:ℝ)^s.val*x a := by
    induction s using Fin.induction with
    | zero => simp only [C.first, Fin.val_zero, pow_zero, one_mul]
    | succ s ih =>
      rw [hV _ _ (C.spine_vertical s), ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
      ring
  exact (C.row_label x hH t i).trans (hsp t)

omit [DecidableEq Data] in
theorem row_mass_eq (x : Data → ℝ)
    (hH : ∀ z y, (z,y) ∈ H.pairs → x z = x y)
    (hV : ∀ z y, (z,y) ∈ V.pairs → x y = 2*x z)
    (t : Fin (C.height+1)) :
    (∑ i : Fin C.width, x (C.cell (t,i))) = C.width * ((2:ℝ)^t.val * x a) := by
  simp only [Cylinder.cell, weight_eq C x hH hV, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- On one complete cylinder, all exact profiles with a fixed first
weight coincide. This is a proved one-dimensional kernel restriction. -/
theorem profile_unique (x y : Data → ℝ)
    (hxH : ∀ z w, (z,w) ∈ H.pairs → x z = x w)
    (hxV : ∀ z w, (z,w) ∈ V.pairs → x w = 2*x z)
    (hyH : ∀ z w, (z,w) ∈ H.pairs → y z = y w)
    (hyV : ∀ z w, (z,w) ∈ V.pairs → y w = 2*y z)
    (ha : x a = y a) {z : Data} (hz : z ∈ vertices C) : x z = y z := by
  obtain ⟨t,ht⟩ := (mem_vertices C z).mp hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  rw [weight_eq C x hxH hxV, weight_eq C y hyH hyV, ha]

end TuranUniversality.StructuralThree.ZeroCylinderGeometry
