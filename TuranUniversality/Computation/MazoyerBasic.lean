module

public import TuranUniversality.Computation.MazoyerConstructions

/-!
# Actual A/B/C signal propagation in Mazoyer's automaton

Lean translation of Jean Duprat's `basic.v`, LGPL-2.1-or-later; see the exact
archived source and license in `docs/reference/mazoyer-duprat-firing-squad/`.
All elementary laws in these arbitrary-width signal lemmas are discharged by
the concrete 216-entry table.  No synchronization-correctness hypothesis is
used.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

def ColorAt (N : ℕ) (c : Color) : LocalProp := fun t x => state N t x = c

/-- A literal entry of the finite table is a genuine space-time local law. -/
theorem colorLaw (N : ℕ) {a b c d : Color} (h : transition a b c = d) :
    Law (ColorAt N a) (ColorAt N b) (ColorAt N c) (ColorAt N d) := by
  intro t x ha hb hc
  change state N (t + 1) (x + 1) = d
  rw [state_step, ha, hb, hc]
  exact h

theorem colorRightLaw (N : ℕ) {b c d : Color}
    (h : ∀ a, transition a b c = d) :
    RightLaw (ColorAt N b) (ColorAt N c) (ColorAt N d) := by
  intro t x hb hc
  change state N (t + 1) x = d
  cases x with
  | zero => rw [state_boundary, hb, hc]; exact h L
  | succ x => rw [state_step, hb, show x + 2 = (x + 1) + 1 from rfl, hc]; exact h _

/-- Compute the next actual colour from three named predecessor colours. -/
theorem color_step {N t x : ℕ} {a b c : Color}
    (ha : ColorAt N a t x) (hb : ColorAt N b t (x + 1))
    (hc : ColorAt N c t (x + 2)) :
    ColorAt N (transition a b c) (t + 1) (x + 1) :=
  colorLaw N rfl t x ha hb hc

structure ABasic (N t x n : ℕ) : Prop where
  large : 2 < n
  first : Diagonal t x n (ColorAt N L) (ColorAt N A) (ColorAt N L)
  second : Diagonal (t + 1) x n (ColorAt N L) (ColorAt N A) (ColorAt N L)

structure BBasic (N t x n : ℕ) : Prop where
  large : 2 < n
  first : Diagonal' t x n (ColorAt N L) (ColorAt N G) (ColorAt N B) (ColorAt N L)
  second : Diagonal (t + 1) x n (ColorAt N L) (ColorAt N B) (ColorAt N L)

structure CBasic (N t x n : ℕ) : Prop where
  large : 1 < n
  first : Diagonal t x n (ColorAt N L) (ColorAt N C) (ColorAt N L)
  second : Diagonal (t + 1) x n (ColorAt N L) (ColorAt N C) (ColorAt N L)

variable {N t x n : ℕ}

theorem A_A (h : ABasic N t x n)
    (h₂ : ColorAt N L (t + 2) (x + n)) (h₃ : ColorAt N L (t + 3) (x + n)) :
    ABasic N (t + 2) x n := by
  have hR := colorRightLaw N (b := L) (c := A) (d := L) (by intro a; cases a <;> rfl)
  have d₂ := DDD (d₀ := h.first) (d₁ := h.second) (P'' := ColorAt N L)
    (Q'' := ColorAt N A) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) hR h₂
  refine ⟨h.large, d₂, ?_⟩
  have hd₂ : Diagonal ((t + 1) + 1) x n (ColorAt N L) (ColorAt N A) (ColorAt N L) := by
    simpa [Nat.add_assoc] using d₂
  simpa [Nat.add_assoc] using DDD (d₀ := h.second) (d₁ := hd₂)
    (P'' := ColorAt N L) (Q'' := ColorAt N A) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) (colorLaw N rfl) hR (by simpa [Nat.add_assoc] using h₃)

theorem B_B (h : BBasic N t x n)
    (h₂ : ColorAt N L (t + 2) (x + n)) (h₃ : ColorAt N L (t + 3) (x + n)) :
    BBasic N (t + 2) x n := by
  have hR := colorRightLaw N (b := L) (c := B) (d := L) (by intro a; cases a <;> rfl)
  have d₂ := D'DD' (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N L) (Q'' := ColorAt N B) (R'' := ColorAt N G) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) (colorLaw N rfl) hR h₂
  refine ⟨h.large, d₂, ?_⟩
  have hd₂ : Diagonal' ((t + 1) + 1) x n (ColorAt N L) (ColorAt N G)
      (ColorAt N B) (ColorAt N L) := by simpa [Nat.add_assoc] using d₂
  simpa [Nat.add_assoc] using DD'D (d₀ := h.second) (d₁ := hd₂)
    (P'' := ColorAt N L) (Q'' := ColorAt N B) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) hR (by simpa [Nat.add_assoc] using h₃)

theorem C_C (h : CBasic N t x n)
    (h₂ : ColorAt N L (t + 2) (x + n)) (h₃ : ColorAt N L (t + 3) (x + n)) :
    CBasic N (t + 2) x n := by
  have hR := colorRightLaw N (b := L) (c := C) (d := L) (by intro a; cases a <;> rfl)
  have d₂ := DDD (d₀ := h.first) (d₁ := h.second) (P'' := ColorAt N L)
    (Q'' := ColorAt N C) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) hR h₂
  refine ⟨h.large, d₂, ?_⟩
  have hd₂ : Diagonal ((t + 1) + 1) x n (ColorAt N L) (ColorAt N C) (ColorAt N L) := by
    simpa [Nat.add_assoc] using d₂
  simpa [Nat.add_assoc] using DDD (d₀ := h.second) (d₁ := hd₂)
    (P'' := ColorAt N L) (Q'' := ColorAt N C) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) (colorLaw N rfl) hR (by simpa [Nat.add_assoc] using h₃)

theorem A_B (h : ABasic N t x n)
    (h₁ : ColorAt N L (t + 1) (x + 1 + n)) (h₂ : ColorAt N L (t + 2) (x + 1 + n)) :
    BBasic N (t + 1) (x + 1) n := by
  have d₁ := DD_D' (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N L) (Q'' := ColorAt N B) (R'' := ColorAt N G) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) h.large h₁
  refine ⟨h.large, d₁, ?_⟩
  simpa [Nat.add_assoc] using D_D'D (d₀ := h.second) (d₁ := d₁)
    (P'' := ColorAt N L) (Q'' := ColorAt N B) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) (by simpa [Nat.add_assoc] using h₂)

theorem C_A (h : CBasic N t x n)
    (h₁ : ColorAt N L (t + 1) (x + (n + 1))) (h₂ : ColorAt N L (t + 2) (x + (n + 1))) :
    ABasic N (t + 1) x (n + 1) := by
  have hR := colorRightLaw N (b := L) (c := A) (d := L) (by intro a; cases a <;> rfl)
  have d₁ := DD_Ddollar (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N L) (Q'' := ColorAt N A) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    hR h₁
  refine ⟨by have := h.large; omega, d₁, ?_⟩
  simpa [Nat.add_assoc] using D_DDdollar (d₀ := h.second) (d₁ := d₁)
    (P'' := ColorAt N L) (Q'' := ColorAt N A) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) hR (by simpa [Nat.add_assoc] using h₂)

theorem B_C (h : BBasic N t x n)
    (h₁ : ColorAt N L (t + 1) (x + 1 + n)) (h₂ : ColorAt N L (t + 2) (x + 1 + n)) :
    CBasic N (t + 1) (x + 1) n := by
  have d₁ := D'D_D (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N L) (Q'' := ColorAt N C) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    h₁
  refine ⟨by have := h.large; omega, d₁, ?_⟩
  simpa [Nat.add_assoc] using D_DD (d₀ := h.second) (d₁ := d₁)
    (P'' := ColorAt N L) (Q'' := ColorAt N C) (colorLaw N rfl) (colorLaw N rfl)
    (colorLaw N rfl) (by simpa [Nat.add_assoc] using h₂)

theorem GA_G : RightLaw (ColorAt N G) (ColorAt N A) (ColorAt N G) :=
  colorRightLaw N transition_general_A

theorem GB_G : RightLaw (ColorAt N G) (ColorAt N B) (ColorAt N G) :=
  colorRightLaw N transition_general_B

theorem GC_G : RightLaw (ColorAt N G) (ColorAt N C) (ColorAt N G) :=
  colorRightLaw N transition_general_C

theorem GA_dollarC (hG : ColorAt N G t x) (hA : ColorAt N A t (x + 1)) :
    ColorAt N C (t + 1) (x + 1) := by
  change state N (t + 1) (x + 1) = C
  rw [state_step, hG, hA]
  cases state N t (x + 2) <;> rfl

theorem GBA_dollarC : Law (ColorAt N G) (ColorAt N B) (ColorAt N A) (ColorAt N C) :=
  colorLaw N rfl

theorem GBG_dollarG : Law (ColorAt N G) (ColorAt N B) (ColorAt N G) (ColorAt N G) :=
  colorLaw N rfl

theorem GBC_dollarB : Law (ColorAt N G) (ColorAt N B) (ColorAt N C) (ColorAt N B) :=
  colorLaw N rfl

theorem GC_dollarB (hG : ColorAt N G t x) (hC : ColorAt N C t (x + 1)) :
    ColorAt N B (t + 1) (x + 1) := by
  change state N (t + 1) (x + 1) = B
  rw [state_step, hG, hC]
  cases state N t (x + 2) <;> rfl

end TuranUniversality.Computation.Mazoyer
