module

public import TuranUniversality.StructuralThree.PhysicalZeroDefect

@[expose] public section

/-! # The actual three partial matchings of the phase component

The source side contains payload vertices and seeds; the target side contains
phase ports. The only additional conditions are the local opposite-type rule
for a common J/F port and the single payload--J anchor. Completeness and the
four-vertex component are not part of this structure.
-/

namespace TuranUniversality.Weighted.PartialMatching

universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
  {U : Finset A} {V : Finset B}

/-- Reverse the actual ordered pairs of a partial matching. -/
def reverse (D : PartialMatching U V) : PartialMatching V U where
  pairs := D.pairs.image Prod.swap
  left_mem := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact D.right_mem q hq
  right_mem := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact D.left_mem q hq
  left_injective := by
    intro p hp q hq heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Prod.swap (D.right_injective ha hb heq)
  right_injective := by
    intro p hp q hq heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg Prod.swap (D.left_injective ha hb heq)

@[simp] theorem mem_reverse (D : PartialMatching U V) (a : A) (b : B) :
    (b, a) ∈ D.reverse.pairs ↔ (a, b) ∈ D.pairs := by
  constructor
  · intro h
    obtain ⟨p, hp, hswap⟩ := Finset.mem_image.mp h
    have heq : p = (a, b) := by simpa using congrArg Prod.swap hswap
    exact heq ▸ hp
  · intro h
    exact Finset.mem_image.mpr ⟨(a, b), h, rfl⟩

theorem reverse_weight (D : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    D.reverse.weight y x = D.weight x y := by
  unfold weight reverse
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  · intro p _ q _ h
    simpa using congrArg Prod.swap h

theorem reverse_defect (D : PartialMatching U V) (x : A → ℝ) (y : B → ℝ) :
    D.reverse.defect y x = D.defect x y := by
  rw [D.reverse.defect_identity, D.defect_identity, D.reverse_weight]
  ring

end TuranUniversality.Weighted.PartialMatching

namespace TuranUniversality.StructuralThree.PhaseRelations

open Weighted

universe u
variable {Data : Type u} [DecidableEq Data]

omit [DecidableEq Data] in
theorem pair_left_unique {U V : Finset Data} (P : PartialMatching U V)
    {x y z : Data} (hxy : (x, y) ∈ P.pairs) (hxz : (x, z) ∈ P.pairs) : y = z :=
  congrArg Prod.snd (P.left_injective hxy hxz rfl)

omit [DecidableEq Data] in
theorem pair_right_unique {U V : Finset Data} (P : PartialMatching U V)
    {x y z : Data} (hxz : (x, z) ∈ P.pairs) (hyz : (y, z) ∈ P.pairs) : x = y :=
  congrArg Prod.fst (P.right_injective hxz hyz rfl)

/-- Three actual partial matchings with exactly the manuscript's phase
type and single-anchor rules. Seeds are the vertices in `X \ payload`. -/
structure System (Data : Type u) [DecidableEq Data] where
  X : Finset Data
  Y : Finset Data
  disjoint : Disjoint X Y
  payload : Finset Data
  payload_subset : payload ⊆ X
  J : PartialMatching X Y
  F : PartialMatching X Y
  G : PartialMatching X Y
  opposite : ∀ u v b, (u, b) ∈ J.pairs → (v, b) ∈ F.pairs →
    (u ∈ payload ↔ v ∉ payload)
  anchor : ∀ p q b c, p ∈ payload → q ∈ payload →
    (p, b) ∈ J.pairs → (q, c) ∈ J.pairs → p = q

namespace System

variable (A : System Data)

def seeds : Finset Data := A.X \ A.payload

/-- Undirected adjacency of the three actual indexed partial matchings. -/
def Neighbor (x y : Data) : Prop :=
  (x, y) ∈ A.J.pairs ∨ (y, x) ∈ A.J.pairs ∨
  (x, y) ∈ A.F.pairs ∨ (y, x) ∈ A.F.pairs ∨
  (x, y) ∈ A.G.pairs ∨ (y, x) ∈ A.G.pairs

def Connected : Data → Data → Prop := Relation.ReflTransGen A.Neighbor

def LeftComplete (x : Data) : Prop :=
  (∃ b, (x, b) ∈ A.J.pairs) ∧
  (∃ b, (x, b) ∈ A.F.pairs) ∧ (∃ b, (x, b) ∈ A.G.pairs)

def RightComplete (b : Data) : Prop :=
  (∃ x, (x, b) ∈ A.J.pairs) ∧
  (∃ x, (x, b) ∈ A.F.pairs) ∧ (∃ x, (x, b) ∈ A.G.pairs)

def ClosedAt (p : Data) : Prop := ∀ x, A.Connected p x →
  (x ∈ A.X → A.LeftComplete x) ∧ (x ∈ A.Y → A.RightComplete x)

theorem neighbor_iff (x y : Data) : A.Neighbor x y ↔
    (x, y) ∈ A.J.pairs ∨ (y, x) ∈ A.J.pairs ∨
    (x, y) ∈ A.F.pairs ∨ (y, x) ∈ A.F.pairs ∨
    (x, y) ∈ A.G.pairs ∨ (y, x) ∈ A.G.pairs := Iff.rfl

theorem connected_refl (x : Data) : A.Connected x x := .refl

theorem neighbor_symm {x y : Data} (h : A.Neighbor x y) : A.Neighbor y x := by
  unfold Neighbor at *
  tauto

theorem connected_symm {x y : Data} (h : A.Connected x y) : A.Connected y x := by
  induction h with
  | refl => exact .refl
  | tail _ hn ih => exact ih.head (A.neighbor_symm hn)

theorem connected_of_J {x b : Data} (h : (x, b) ∈ A.J.pairs) : A.Connected x b :=
  Relation.ReflTransGen.single ((A.neighbor_iff x b).mpr (Or.inl h))

theorem connected_of_F {x b : Data} (h : (x, b) ∈ A.F.pairs) : A.Connected x b :=
  Relation.ReflTransGen.single ((A.neighbor_iff x b).mpr (Or.inr (Or.inr (Or.inl h))))

theorem connected_of_G {x b : Data} (h : (x, b) ∈ A.G.pairs) : A.Connected x b :=
  Relation.ReflTransGen.single ((A.neighbor_iff x b).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

theorem neighbor_right_mem {x y : Data} (h : A.Neighbor x y) : y ∈ A.X ∨ y ∈ A.Y := by
  rcases (A.neighbor_iff x y).mp h with h | h | h | h | h | h
  · exact Or.inr (A.J.right_mem _ h)
  · exact Or.inl (A.J.left_mem _ h)
  · exact Or.inr (A.F.right_mem _ h)
  · exact Or.inl (A.F.left_mem _ h)
  · exact Or.inr (A.G.right_mem _ h)
  · exact Or.inl (A.G.left_mem _ h)

theorem connected_mem {p x : Data} (hp : p ∈ A.X) (h : A.Connected p x) :
    x ∈ A.X ∨ x ∈ A.Y := by
  induction h with
  | refl => exact Or.inl hp
  | tail _ hn _ => exact A.neighbor_right_mem hn

theorem source_ne_port {x b : Data} (hx : x ∈ A.X) (hb : b ∈ A.Y) : x ≠ b :=
  fun h => Finset.disjoint_left.mp A.disjoint hx (h.symm ▸ hb)

/-- A J/F common edge violates the actual opposite-type condition. -/
theorem no_common_JF {x b : Data} (hj : (x, b) ∈ A.J.pairs)
    (hf : (x, b) ∈ A.F.pairs) : False := by
  have hh := A.opposite x x b hj hf
  tauto

def defect (x : Data → ℝ) : ℝ :=
  A.J.defect x x + A.F.defect x x + A.G.defect x x

theorem defect_nonneg (x : Data → ℝ) : 0 ≤ A.defect x :=
  add_nonneg (add_nonneg (A.J.defect_nonneg x x) (A.F.defect_nonneg x x))
    (A.G.defect_nonneg x x)

end System
end TuranUniversality.StructuralThree.PhaseRelations
