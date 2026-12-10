module

public import TuranUniversality.Computation.MazoyerBorder

/-!
# Recursive double diagonals in Mazoyer's synchronizer

Adapted from Jean Duprat's `double_diag.v`, LGPL-2.1-or-later; source and
license are preserved in `docs/reference/mazoyer-duprat-firing-squad/`.

The original uses `n / 3` and `n % 3` in each constructor.  This definition
instead displays the quotient `q` and the exact width `3*q`, `3*q+1`, or
`3*q+2` in the constructor index.  The conditions are exactly the original
ones: `q ≥ 2` for A/B strips and `q ≥ 1` for C strips.  This removes auxiliary
division bookkeeping without changing any geometric or colour requirement.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

inductive DoubleDiagonal (N : ℕ) : ℕ → ℕ → ℕ → Prop
  | four (t x : ℕ) : End4 N t x → DoubleDiagonal N t x 3
  | five (t x : ℕ) : End5 N t x → DoubleDiagonal N t x 4
  | a (t x q : ℕ) (hq : 2 ≤ q) :
      ABasic N t (x + (2 * q - 1)) (q + 1) →
      DoubleDiagonal N (t + (q + 1)) x (2 * q - 1) → DoubleDiagonal N t x (3 * q)
  | b (t x q : ℕ) (hq : 2 ≤ q) :
      BBasic N t (x + 2 * q) (q + 1) →
      DoubleDiagonal N (t + (q + 1)) x (2 * q) → DoubleDiagonal N t x (3 * q + 1)
  | c (t x q : ℕ) (hq : 1 ≤ q) :
      CBasic N t (x + (2 * q + 1)) (q + 1) →
      DoubleDiagonal N (t + (q + 1)) x (2 * q + 1) → DoubleDiagonal N t x (3 * q + 2)

variable {N t x n : ℕ}

theorem DoubleDiagonal.large (h : DoubleDiagonal N t x n) : 3 ≤ n := by
  cases h <;> omega

/-- Every recursively assembled double diagonal reaches two actual general
states at its left endpoint. -/
theorem DD_GG (h : DoubleDiagonal N t x n) :
    ColorAt N G (t + n) x ∧ ColorAt N G (t + n + 1) x := by
  induction h with
  | four t x h => exact four_GG h
  | five t x h => exact five_GG h
  | a t x q hq _ _ ih =>
    constructor
    · convert ih.1 using 1; omega
    · convert ih.2 using 1; omega
  | b t x q hq _ _ ih =>
    constructor
    · convert ih.1 using 1; omega
    · convert ih.2 using 1; omega
  | c t x q hq _ _ ih =>
    constructor
    · convert ih.1 using 1; omega
    · convert ih.2 using 1; omega

/-- Advance a double diagonal two time steps using two actual quiescent top
cells.  This is induction on the recursively assembled strip. -/
theorem DD_hh (h : DoubleDiagonal N t x n)
    (h₂ : ColorAt N L (t + 2) (x + n)) (h₃ : ColorAt N L (t + 3) (x + n)) :
    DoubleDiagonal N (t + 2) x n := by
  induction h with
  | four t x h => exact .four _ _ (four_four h h₂ h₃)
  | five t x h => exact .five _ _ (five_five h h₂ h₃)
  | a t x q hq hA hd ih =>
    have hA' := A_A hA
      (by convert h₂ using 1; omega)
      (by convert h₃ using 1; omega)
    apply DoubleDiagonal.a _ _ q hq hA'
    have htail := ih
      (by convert hA'.first.bottom using 1; omega)
      (by convert hA'.second.bottom using 1; omega)
    convert htail using 1; omega
  | b t x q hq hB hd ih =>
    have hB' := B_B hB
      (by convert h₂ using 1; omega)
      (by convert h₃ using 1; omega)
    apply DoubleDiagonal.b _ _ q hq hB'
    have htail := ih
      (by convert hB'.first.bottom using 1; omega)
      (by convert hB'.second.bottom using 1; omega)
    convert htail using 1; omega
  | c t x q hq hC hd ih =>
    have hC' := C_C hC
      (by convert h₂ using 1; omega)
      (by convert h₃ using 1; omega)
    apply DoubleDiagonal.c _ _ q hq hC'
    have htail := ih
      (by convert hC'.first.bottom using 1; omega)
      (by convert hC'.second.bottom using 1; omega)
    convert htail using 1; omega

/-- Enlarge the width by one while advancing one time step.  The A→B→C→A
cycle is proved from the actual local signal lemmas, including the C→A
carry that raises the displayed quotient. -/
theorem DD_hddollar (h : DoubleDiagonal N t x n)
    (h₁ : ColorAt N L (t + 1) (x + (n + 1)))
    (h₂ : ColorAt N L (t + 2) (x + (n + 1))) :
    DoubleDiagonal N (t + 1) x (n + 1) := by
  induction h with
  | four t x h => exact .five _ _ (four_five h h₁ h₂)
  | five t x h =>
    obtain ⟨hC, h4⟩ := five_four h h₁ h₂
    exact .c _ _ 1 (by omega) hC (.four _ _ h4)
  | a t x q hq hA hd ih =>
    have hB := A_B hA
      (by convert h₁ using 1; omega)
      (by convert h₂ using 1; omega)
    apply DoubleDiagonal.b _ _ q hq
    · convert hB using 1; omega
    · have htail := ih
        (by convert hB.first.bottom using 1; omega)
        (by convert hB.second.bottom using 1; omega)
      convert htail using 1 <;> omega
  | b t x q hq hB hd ih =>
    have hC := B_C hB
      (by convert h₁ using 1; omega)
      (by convert h₂ using 1; omega)
    apply DoubleDiagonal.c _ _ q (by omega)
    · exact hC
    · have htail := ih
        (by convert hC.first.bottom using 1; omega)
        (by convert hC.second.bottom using 1; omega)
      convert htail using 1; omega
  | c t x q hq hC hd ih =>
    have hA := C_A hC
      (by convert h₁ using 1; omega)
      (by convert h₂ using 1; omega)
    have htail := DD_hh hd
      (by convert hA.first.bottom using 1; omega)
      (by convert hA.second.bottom using 1; omega)
    have hnext : DoubleDiagonal N (t + 1) x (3 * (q + 1)) := by
      apply DoubleDiagonal.a _ _ (q + 1) (by omega)
      · convert hA using 1; omega
      · convert htail using 1 <;> omega
    exact hnext

end TuranUniversality.Computation.Mazoyer
