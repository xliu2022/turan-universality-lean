module

public import TuranUniversality.Computation.MazoyerBasic

/-!
# The left-border signal patterns of Mazoyer's synchronizer

Adapted from Jean Duprat's `bord.v`, LGPL-2.1-or-later.  The archived upstream
source, exact commit and license are in
`docs/reference/mazoyer-duprat-firing-squad/`.

Each finite border pattern consists solely of actual colour equations.  The
extension theorems below evaluate the concrete local table and retain the
two successive general states required by the double-diagonal induction.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

structure End1 (N t x : ℕ) : Prop where
  first : ColorAt N G t x
  second : ColorAt N G (t + 1) x

structure End2 (N t x : ℕ) : Prop where
  first : ColorAt N C t (x + 1)
  second : ColorAt N B (t + 1) (x + 1)
  tail : End1 N (t + 1) x

structure End3 (N t x : ℕ) : Prop where
  first : ColorAt N A t (x + 2)
  second : ColorAt N G (t + 1) (x + 2)
  tail : End2 N (t + 1) x

structure End4 (N t x : ℕ) : Prop where
  first : ColorAt N L t (x + 3)
  second : ColorAt N L (t + 1) (x + 3)
  tail : End3 N (t + 1) x

structure End5 (N t x : ℕ) : Prop where
  first : ColorAt N L t (x + 4)
  second : ColorAt N L (t + 1) (x + 4)
  third : ColorAt N G (t + 1) (x + 3)
  fourth : ColorAt N B (t + 2) (x + 3)
  tail : End3 N (t + 2) x

variable {N t x : ℕ}

theorem one_GG (h : End1 N t x) : ColorAt N G t x ∧ ColorAt N G (t + 1) x :=
  ⟨h.first, h.second⟩

theorem two_GG (h : End2 N t x) : ColorAt N G (t + 1) x ∧ ColorAt N G (t + 2) x :=
  one_GG h.tail

theorem three_GG (h : End3 N t x) : ColorAt N G (t + 2) x ∧ ColorAt N G (t + 3) x :=
  two_GG h.tail

theorem four_GG (h : End4 N t x) : ColorAt N G (t + 3) x ∧ ColorAt N G (t + 4) x :=
  three_GG h.tail

theorem five_GG (h : End5 N t x) : ColorAt N G (t + 4) x ∧ ColorAt N G (t + 5) x :=
  three_GG h.tail

theorem one_two (h : End1 N t x)
    (hC : ColorAt N C (t + 1) (x + 1)) (hB : ColorAt N B (t + 2) (x + 1)) :
    End2 N (t + 1) x := by
  have hG₂ := GC_G (t + 1) x h.second hC
  have hG₃ := GB_G (t + 2) x hG₂ hB
  exact ⟨hC, hB, hG₂, hG₃⟩

theorem two_three (h : End2 N t x)
    (hA : ColorAt N A (t + 1) (x + 2)) (hG : ColorAt N G (t + 2) (x + 2)) :
    End3 N (t + 1) x := by
  have hC₂ := GBA_dollarC (t + 1) x h.tail.first h.second hA
  have hB₃ := GC_dollarB h.tail.second hC₂
  exact ⟨hA, hG, one_two h.tail hC₂ hB₃⟩

theorem two_four (h : End2 N t x)
    (hL₂ : ColorAt N L t (x + 2))
    (hL₃ : ColorAt N L t (x + 3)) (hL₃' : ColorAt N L (t + 1) (x + 3)) :
    End4 N t x := by
  have hA : ColorAt N A (t + 1) (x + 2) := color_step h.first hL₂ hL₃
  have hG : ColorAt N G (t + 2) (x + 2) := color_step h.second hA hL₃'
  exact ⟨hL₃, hL₃', two_three h hA hG⟩

theorem three_four (h : End3 N t x)
    (hL₁ : ColorAt N L (t + 1) (x + 3))
    (hL₂ : ColorAt N L (t + 2) (x + 3)) : End3 N (t + 2) x := by
  have hA : ColorAt N A (t + 2) (x + 2) := color_step h.tail.first h.second hL₁
  have hG : ColorAt N G (t + 3) (x + 2) := color_step h.tail.second hA hL₂
  exact two_three h.tail hA hG

theorem three_five (h : End3 N t x)
    (hG₁ : ColorAt N G (t + 1) (x + 3))
    (hB₂ : ColorAt N B (t + 2) (x + 3)) : End3 N (t + 2) x := by
  have hA : ColorAt N A (t + 2) (x + 2) := color_step h.tail.first h.second hG₁
  have hG : ColorAt N G (t + 3) (x + 2) := color_step h.tail.second hA hB₂
  exact two_three h.tail hA hG

theorem four_four (h : End4 N t x)
    (hL₂ : ColorAt N L (t + 2) (x + 3))
    (hL₃ : ColorAt N L (t + 3) (x + 3)) : End4 N (t + 2) x :=
  ⟨hL₂, hL₃, three_four h.tail hL₂ hL₃⟩

theorem five_five (h : End5 N t x)
    (hL₂ : ColorAt N L (t + 2) (x + 4))
    (hL₃ : ColorAt N L (t + 3) (x + 4)) : End5 N (t + 2) x := by
  have hG₃ : ColorAt N G (t + 3) (x + 3) := color_step h.tail.first h.fourth hL₂
  have hB₄ : ColorAt N B (t + 4) (x + 3) := color_step h.tail.second hG₃ hL₃
  exact ⟨hL₂, hL₃, hG₃, hB₄, three_five h.tail hG₃ hB₄⟩

theorem four_five (h : End4 N t x)
    (hL₁ : ColorAt N L (t + 1) (x + 4))
    (hL₂ : ColorAt N L (t + 2) (x + 4)) : End5 N (t + 1) x := by
  have hG₂ : ColorAt N G (t + 2) (x + 3) := color_step h.tail.first h.second hL₁
  have hB₃ : ColorAt N B (t + 3) (x + 3) := color_step h.tail.second hG₂ hL₂
  exact ⟨hL₁, hL₂, hG₂, hB₃, three_five h.tail hG₂ hB₃⟩

/-- The longer border creates a concrete two-cell-offset C signal and closes
as a shorter border three steps later. -/
theorem five_four (h : End5 N t x)
    (hL₁ : ColorAt N L (t + 1) (x + 5))
    (hL₂ : ColorAt N L (t + 2) (x + 5)) :
    CBasic N (t + 1) (x + 3) 2 ∧ End4 N (t + 3) x := by
  have hC₂ : ColorAt N C (t + 2) (x + 4) := color_step h.third h.second hL₁
  have hL₃ : ColorAt N L (t + 3) (x + 3) := color_step h.tail.first h.fourth hC₂
  have hC₃ : ColorAt N C (t + 3) (x + 4) := color_step h.fourth hC₂ hL₂
  have hL₄ : ColorAt N L (t + 4) (x + 3) := color_step h.tail.second hL₃ hC₃
  constructor
  · exact ⟨by omega, diagonal_two _ _ _ _ hL₁ hC₂ hL₃,
      diagonal_two _ _ _ _ hL₂ hC₃ hL₄⟩
  · exact ⟨hL₃, hL₄, three_four h.tail hL₃ hL₄⟩

end TuranUniversality.Computation.Mazoyer
