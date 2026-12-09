module

public import TuranUniversality.Hypergraph.Polynomial

@[expose] public section

/-! # Finite probability trees for guarded reduction

A `FiniteLaw` is a finite binary tree of convex combinations. Its expectation
is an ordinary real number; no measure-theoretic or almost-sure convention is
needed. `All` records facts at every leaf, including a branch of weight zero.
The latter convention makes legality and finite termination transparent.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree

universe u v w

/-- A finite distribution represented by a binary probability tree. -/
inductive FiniteLaw (α : Type u) : Type u where
  | pure (a : α) : FiniteLaw α
  | mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
      (left right : FiniteLaw α) : FiniteLaw α

namespace FiniteLaw

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The exact expectation of a real observable on a finite probability tree. -/
def expect : FiniteLaw α → (α → ℝ) → ℝ
  | .pure a, f => f a
  | .mix p _ _ left right, f => p * left.expect f + (1 - p) * right.expect f

/-- A predicate holds at every leaf, including leaves of probability zero. -/
def All : FiniteLaw α → (α → Prop) → Prop
  | .pure a, P => P a
  | .mix _ _ _ left right, P => left.All P ∧ right.All P

@[simp] theorem expect_pure (a : α) (f : α → ℝ) : (FiniteLaw.pure a).expect f = f a := rfl

@[simp] theorem expect_mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (left right : FiniteLaw α) (f : α → ℝ) :
    (FiniteLaw.mix p hp hp1 left right).expect f =
      p * left.expect f + (1 - p) * right.expect f := rfl

@[simp] theorem all_pure (a : α) (P : α → Prop) : (FiniteLaw.pure a).All P ↔ P a := Iff.rfl

@[simp] theorem all_mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (left right : FiniteLaw α) (P : α → Prop) :
    (FiniteLaw.mix p hp hp1 left right).All P ↔ left.All P ∧ right.All P := Iff.rfl

theorem all_of_forall (μ : FiniteLaw α) {P : α → Prop} (h : ∀ a, P a) : μ.All P := by
  induction μ with
  | pure a => exact h a
  | mix p hp hp1 left right ihl ihr => exact ⟨ihl, ihr⟩

theorem All.imp {μ : FiniteLaw α} {P Q : α → Prop}
    (h : μ.All P) (hPQ : ∀ a, P a → Q a) : μ.All Q := by
  induction μ with
  | pure a => exact hPQ a h
  | mix p hp hp1 left right ihl ihr => exact ⟨ihl h.1, ihr h.2⟩

theorem all_and (μ : FiniteLaw α) (P Q : α → Prop) :
    μ.All (fun a => P a ∧ Q a) ↔ μ.All P ∧ μ.All Q := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr =>
      simp only [all_mix, ihl, ihr]
      tauto

theorem All.and {μ : FiniteLaw α} {P Q : α → Prop}
    (hP : μ.All P) (hQ : μ.All Q) : μ.All (fun a => P a ∧ Q a) :=
  (all_and μ P Q).mpr ⟨hP, hQ⟩

theorem all_forall {ι : Sort v} (μ : FiniteLaw α) (P : ι → α → Prop) :
    μ.All (fun a => ∀ i, P i a) ↔ ∀ i, μ.All (P i) := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr =>
      simp only [all_mix, ihl, ihr, forall_and]

/-- A state occurs as a leaf, whether or not its branch has positive weight. -/
def Leaf : FiniteLaw α → α → Prop
  | .pure a, b => a = b
  | .mix _ _ _ left right, b => left.Leaf b ∨ right.Leaf b

theorem all_iff_forall_leaf (μ : FiniteLaw α) (P : α → Prop) :
    μ.All P ↔ ∀ a, μ.Leaf a → P a := by
  induction μ with
  | pure a => simp [All, Leaf]
  | mix p hp hp1 left right ihl ihr =>
      simp only [All, Leaf, ihl, ihr, or_imp, forall_and]

theorem All.of_leaf {μ : FiniteLaw α} {P : α → Prop}
    (h : μ.All P) {a : α} (ha : μ.Leaf a) : P a :=
  (all_iff_forall_leaf μ P).mp h a ha

theorem exists_leaf (μ : FiniteLaw α) : ∃ a, μ.Leaf a := by
  induction μ with
  | pure a => exact ⟨a, rfl⟩
  | mix p hp hp1 left right ihl ihr =>
      obtain ⟨a, ha⟩ := ihl
      exact ⟨a, Or.inl ha⟩

/-- The maximum number of binary choices along a branch. -/
def depth : FiniteLaw α → ℕ
  | .pure _ => 0
  | .mix _ _ _ left right => max left.depth right.depth + 1

@[simp] theorem depth_pure (a : α) : (FiniteLaw.pure a).depth = 0 := rfl

@[simp] theorem depth_mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (left right : FiniteLaw α) :
    (FiniteLaw.mix p hp hp1 left right).depth = max left.depth right.depth + 1 := rfl

@[simp] theorem expect_const (μ : FiniteLaw α) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [expect_mix, ihl, ihr]; ring

theorem expect_add (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a + g a) = μ.expect f + μ.expect g := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [expect_mix, ihl, ihr]; ring

theorem expect_sub (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.expect (fun a => f a - g a) = μ.expect f - μ.expect g := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [expect_mix, ihl, ihr]; ring

theorem expect_smul (μ : FiniteLaw α) (c : ℝ) (f : α → ℝ) :
    μ.expect (fun a => c * f a) = c * μ.expect f := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [expect_mix, ihl, ihr]; ring

theorem expect_mul_const (μ : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    μ.expect (fun a => f a * c) = μ.expect f * c := by
  simpa only [mul_comm] using expect_smul μ c f

theorem expect_sum {ι : Type v} (μ : FiniteLaw α) (s : Finset ι) (f : ι → α → ℝ) :
    μ.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

theorem expect_nonneg {μ : FiniteLaw α} {f : α → ℝ}
    (h : μ.All (fun a => 0 ≤ f a)) : 0 ≤ μ.expect f := by
  induction μ with
  | pure a => exact h
  | mix p hp hp1 left right ihl ihr =>
      exact add_nonneg (mul_nonneg hp (ihl h.1))
        (mul_nonneg (sub_nonneg.mpr hp1) (ihr h.2))

theorem expect_mono {μ : FiniteLaw α} {f g : α → ℝ}
    (h : μ.All (fun a => f a ≤ g a)) : μ.expect f ≤ μ.expect g := by
  induction μ with
  | pure a => exact h
  | mix p hp hp1 left right ihl ihr =>
      exact add_le_add (mul_le_mul_of_nonneg_left (ihl h.1) hp)
        (mul_le_mul_of_nonneg_left (ihr h.2) (sub_nonneg.mpr hp1))

theorem expect_congr {μ : FiniteLaw α} {f g : α → ℝ}
    (h : μ.All (fun a => f a = g a)) : μ.expect f = μ.expect g :=
  le_antisymm (expect_mono (h.imp fun _ ha => ha.le))
    (expect_mono (h.imp fun _ ha => ha.ge))

theorem expect_le {μ : FiniteLaw α} {f : α → ℝ} {c : ℝ}
    (h : μ.All (fun a => f a ≤ c)) : μ.expect f ≤ c := by
  simpa using expect_mono h

theorem le_expect {μ : FiniteLaw α} {f : α → ℝ} {c : ℝ}
    (h : μ.All (fun a => c ≤ f a)) : c ≤ μ.expect f := by
  simpa using expect_mono h

theorem exists_leaf_ge_expect (μ : FiniteLaw α) (f : α → ℝ) :
    ∃ a, μ.Leaf a ∧ μ.expect f ≤ f a := by
  induction μ with
  | pure a => exact ⟨a, rfl, le_rfl⟩
  | mix p hp hp1 left right ihl ihr =>
      by_cases h : left.expect f ≤ right.expect f
      · obtain ⟨a, ha, hfa⟩ := ihr
        refine ⟨a, Or.inr ha, ?_⟩
        have hmean : p * left.expect f + (1 - p) * right.expect f ≤ right.expect f := by
          nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
        exact hmean.trans hfa
      · obtain ⟨a, ha, hfa⟩ := ihl
        refine ⟨a, Or.inl ha, ?_⟩
        have hmean : p * left.expect f + (1 - p) * right.expect f ≤ left.expect f := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr (le_of_not_ge h))]
        exact hmean.trans hfa

theorem exists_leaf_le_expect (μ : FiniteLaw α) (f : α → ℝ) :
    ∃ a, μ.Leaf a ∧ f a ≤ μ.expect f := by
  obtain ⟨a, ha, hfa⟩ := μ.exists_leaf_ge_expect (fun a => (-1) * f a)
  rw [expect_smul] at hfa
  exact ⟨a, ha, by linarith⟩

/-- Replace each leaf by another finite probability tree. -/
def bind : FiniteLaw α → (α → FiniteLaw β) → FiniteLaw β
  | .pure a, f => f a
  | .mix p hp hp1 left right, f => .mix p hp hp1 (left.bind f) (right.bind f)

@[simp] theorem bind_pure (a : α) (f : α → FiniteLaw β) : (FiniteLaw.pure a).bind f = f a := rfl

@[simp] theorem bind_mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (left right : FiniteLaw α) (f : α → FiniteLaw β) :
    (FiniteLaw.mix p hp hp1 left right).bind f = FiniteLaw.mix p hp hp1 (left.bind f) (right.bind f) := rfl

theorem expect_bind (μ : FiniteLaw α) (f : α → FiniteLaw β) (g : β → ℝ) :
    (μ.bind f).expect g = μ.expect (fun a => (f a).expect g) := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [bind_mix, expect_mix, ihl, ihr]

theorem all_bind (μ : FiniteLaw α) (f : α → FiniteLaw β) (P : β → Prop) :
    (μ.bind f).All P ↔ μ.All (fun a => (f a).All P) := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr => simp only [bind_mix, all_mix, ihl, ihr]

/-- The image of a finite law under a deterministic map. -/
def map (μ : FiniteLaw α) (f : α → β) : FiniteLaw β := μ.bind (fun a => .pure (f a))

theorem expect_map (μ : FiniteLaw α) (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (fun a => g (f a)) := by
  simp [map, expect_bind]

theorem all_map (μ : FiniteLaw α) (f : α → β) (P : β → Prop) :
    (μ.map f).All P ↔ μ.All (fun a => P (f a)) := by
  simp [map, all_bind]

end FiniteLaw
end TuranUniversality.StructuralThree
