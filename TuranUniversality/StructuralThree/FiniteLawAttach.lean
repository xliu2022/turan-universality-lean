module

public import TuranUniversality.StructuralThree.FiniteReductionLaw

@[expose] public section

/-! # Attaching a proved leaf invariant to a finite probability law

An invariant holding at every leaf can be retained in the leaf type itself.
This allows subsequent probability trees to depend on the invariant without
inventing fallback branches for states that the original law never reaches.
-/

namespace TuranUniversality.StructuralThree.FiniteLaw

universe u
variable {α : Type u} {P : α → Prop}

/-- Retain a proved leaf invariant as a subtype certificate at every leaf. -/
def attach : (μ : FiniteLaw α) → μ.All P → FiniteLaw {a // P a}
  | .pure a, h => .pure ⟨a, h⟩
  | .mix p hp hp1 left right, h =>
      .mix p hp hp1 (attach left h.1) (attach right h.2)

@[simp] theorem attach_pure (a : α) (h : (FiniteLaw.pure a).All P) :
    (FiniteLaw.pure a).attach h = .pure ⟨a, h⟩ := rfl

@[simp] theorem attach_mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (left right : FiniteLaw α) (h : (FiniteLaw.mix p hp hp1 left right).All P) :
    (FiniteLaw.mix p hp hp1 left right).attach h =
      .mix p hp hp1 (left.attach h.1) (right.attach h.2) := rfl

theorem expect_attach (μ : FiniteLaw α) (h : μ.All P) (f : α → ℝ) :
    (μ.attach h).expect (fun a => f a.val) = μ.expect f := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr =>
      simp only [attach_mix, expect_mix, ihl h.1, ihr h.2]

theorem all_attach (μ : FiniteLaw α) (h : μ.All P) (Q : {a // P a} → Prop) :
    (μ.attach h).All Q ↔ μ.All (fun a => ∀ ha : P a, Q ⟨a, ha⟩) := by
  induction μ with
  | pure a =>
      change Q ⟨a, h⟩ ↔ ∀ ha : P a, Q ⟨a, ha⟩
      exact ⟨fun hQ _ => hQ, fun hQ => hQ h⟩
  | mix p hp hp1 left right ihl ihr =>
      simp only [attach_mix, all_mix, ihl h.1, ihr h.2]

theorem all_attach_val (μ : FiniteLaw α) (h : μ.All P) (Q : α → Prop) :
    (μ.attach h).All (fun a => Q a.val) ↔ μ.All Q := by
  rw [all_attach]
  constructor
  · intro hQ
    exact ((all_and μ _ _).mpr ⟨h, hQ⟩).imp fun a ha => ha.2 ha.1
  · intro hQ
    exact hQ.imp fun _ ha _ => ha

theorem depth_attach (μ : FiniteLaw α) (h : μ.All P) :
    (μ.attach h).depth = μ.depth := by
  induction μ with
  | pure a => rfl
  | mix p hp hp1 left right ihl ihr =>
      simp only [attach_mix, depth_mix, ihl h.1, ihr h.2]

end TuranUniversality.StructuralThree.FiniteLaw
