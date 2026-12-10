module

public import TuranUniversality.Computation.MazoyerDoubleDiagonal

/-!
# Initial rows, quiescent triangles and vertical generals

Adapted from Jean Duprat's `vertical.v`, LGPL-2.1-or-later; source and license
are archived in `docs/reference/mazoyer-duprat-firing-squad/`.
These theorems build the recursive double diagonal from actual finite
horizontal rows of colours.  No recursive-diagonal existence is assumed.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

variable {N t x n : ℕ}

theorem Ht1_End2 (h : Horizontal1 t x n (ColorAt N G) (ColorAt N C) (ColorAt N L)) :
    End2 N t x := by
  have hB := GC_dollarB h.first h.second
  have hG := GC_G t x h.first h.second
  exact ⟨h.second, hB, hG, GB_G (t + 1) x hG hB⟩

theorem Ht1_End4 (hn : 0 < n)
    (h : Horizontal1 t x n (ColorAt N G) (ColorAt N C) (ColorAt N L)) :
    End4 N t x := by
  have hL₂ : ColorAt N L t (x + 2) := by simpa using h.rest 0 (by omega)
  have hL₃ : ColorAt N L t (x + 3) := h.rest 1 (by omega)
  have hL₃' : ColorAt N L (t + 1) (x + 3) := by
    change state N (t + 1) ((x + 2) + 1) = L
    rw [state_step, hL₂, hL₃, transition_quiescent]
  exact two_four (Ht1_End2 h) hL₂ hL₃ hL₃'

theorem Hor_tr_inf (h : Horizontal t x n (ColorAt N L)) :
    Triangle t x n (ColorAt N L) := by
  intro dt dx hdx hdt
  exact quiescent_triangle N t x n h dt dx hdt hdx

theorem Ht1_bissect
    (h : Horizontal1 t x n (ColorAt N G) (ColorAt N C) (ColorAt N L))
    {d : ℕ} (hd : d + 1 ≤ n) :
    ColorAt N L (t + d) ((x + 2) + (d + 1)) ∧
      ColorAt N L (t + (d + 1)) ((x + 2) + (d + 1)) := by
  have htri := Hor_tr_inf h.rest
  exact ⟨htri d (d + 1) hd (by omega), htri (d + 1) (d + 1) hd (by omega)⟩

theorem Ht1_DD
    (h : Horizontal1 t x n (ColorAt N G) (ColorAt N C) (ColorAt N L)) :
    ∀ d, d + 1 ≤ n → DoubleDiagonal N (t + d) x (d + 3) := by
  intro d
  induction d with
  | zero =>
    intro hd
    simpa using DoubleDiagonal.four t x (Ht1_End4 (by omega) h)
  | succ d ih =>
    intro hd
    have hh := ih (by omega)
    have hb := Ht1_bissect h (d := d + 1) hd
    have hnext := DD_hddollar hh
      (by convert hb.1 using 1 ; omega)
      (by convert hb.2 using 1 ; omega)
    exact hnext

theorem Ht1_DDf
    (h : Horizontal1 t x (n + 1) (ColorAt N G) (ColorAt N C) (ColorAt N L)) :
    DoubleDiagonal N (t + n) x (n + 3) := Ht1_DD h n (by omega)

theorem Ht1_VV
    (h : Horizontal1 t x n (ColorAt N G) (ColorAt N C) (ColorAt N L)) :
    Vertical (t + 1) x (2 * n + 1) (ColorAt N G) := by
  apply vertical_pairs
  intro d hd
  cases d with
  | zero => simpa using two_GG (Ht1_End2 h)
  | succ d =>
    have hh := DD_GG (Ht1_DD h d (by omega))
    constructor
    · convert hh.1 using 1 ; omega
    · convert hh.2 using 1 ; omega

theorem Ht0_bissect (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L))
    {d : ℕ} (hd : d + 1 ≤ n) :
    ColorAt N L (t + d) (d + 2) ∧ ColorAt N L (t + (d + 1)) (d + 2) := by
  have htri := Hor_tr_inf h.rest
  constructor
  · convert htri d (d + 1) hd (by omega) using 1 ; omega
  · convert htri (d + 1) (d + 1) hd (by omega) using 1 ; omega

theorem Ht0_A10 (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    ColorAt N A (t + 1) 0 := by
  have hL : ColorAt N L t 1 := by simpa using h.rest 0 (by omega)
  change state N (t + 1) 0 = A
  rw [state_boundary, h.first, hL]
  rfl

theorem Ht0_C11 (hn : 0 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    ColorAt N C (t + 1) 1 := by
  have hL₁ : ColorAt N L t 1 := by simpa using h.rest 0 (by omega)
  have hL₂ : ColorAt N L t 2 := by simpa using h.rest 1 (by omega)
  exact color_step h.first hL₁ hL₂

theorem Ht0_G20 (hn : 0 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    ColorAt N G (t + 2) 0 := by
  change state N ((t + 1) + 1) 0 = G
  rw [state_boundary, Ht0_A10 h, Ht0_C11 hn h]
  rfl

theorem Ht0_B21 (hn : 0 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    ColorAt N B (t + 2) 1 := by
  change state N ((t + 1) + 1) (0 + 1) = B
  rw [state_step, Ht0_A10 h, Ht0_C11 hn h]
  cases state N (t + 1) 2 <;> rfl

theorem Ht0_End2 (hn : 0 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) : End2 N (t + 1) 0 := by
  have hG := Ht0_G20 hn h
  have hB := Ht0_B21 hn h
  exact ⟨Ht0_C11 hn h, hB, hG, GB_G (t + 2) 0 hG hB⟩

theorem Ht0_End4 (hn : 1 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) : End4 N (t + 1) 0 := by
  have hb₀ := Ht0_bissect h (d := 0) (by omega)
  have hb₁ := Ht0_bissect h (d := 1) (by omega)
  exact two_four (Ht0_End2 (by omega) h) hb₀.2 hb₁.1 hb₁.2

theorem Ht0_DD
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    ∀ d, d + 2 ≤ n → DoubleDiagonal N (t + 1 + d) 0 (d + 3) := by
  intro d
  induction d with
  | zero =>
    intro hd
    simpa using DoubleDiagonal.four (t + 1) 0 (Ht0_End4 (by omega) h)
  | succ d ih =>
    intro hd
    have hh := ih (by omega)
    have hb := Ht0_bissect h (d := d + 2) hd
    have hnext := DD_hddollar hh
      (by convert hb.1 using 1 <;> omega)
      (by convert hb.2 using 1 <;> omega)
    exact hnext

theorem Ht0_DDf (hn : 1 < n)
    (h : Horizontal0 t 0 n (ColorAt N G) (ColorAt N L)) :
    DoubleDiagonal N (t + (n - 1)) 0 (n + 1) := by
  have hh := Ht0_DD h (n - 2) (by omega)
  convert hh using 1 <;> omega

end TuranUniversality.Computation.Mazoyer
