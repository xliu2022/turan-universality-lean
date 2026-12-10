module

public import TuranUniversality.Computation.MazoyerBasic

/-!
# Reflection and upper triangles of the actual Mazoyer automaton

Adapted from Jean Duprat's `reflection.v`, LGPL-2.1-or-later.  The original
source, commit and license are retained in
`docs/reference/mazoyer-duprat-firing-squad/`.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

structure UA (N t x n : ℕ) : Prop where
  large : 1 < n
  diag : Diagonal t x n (ColorAt N G) (ColorAt N A) (ColorAt N G)

structure UAB (N t x n : ℕ) : Prop where
  large : 2 < n
  first : Diagonal' t x n (ColorAt N G) (ColorAt N G) (ColorAt N B) (ColorAt N G)
  second : Diagonal (t + 1) x n (ColorAt N G) (ColorAt N A) (ColorAt N G)

structure ZCB (N t x n : ℕ) : Prop where
  large : 1 < n
  first : Diagonal t x n (ColorAt N G) (ColorAt N C) (ColorAt N G)
  second : Diagonal (t + 1) x n (ColorAt N G) (ColorAt N B) (ColorAt N G)

variable {N t x n : ℕ}

theorem B_UA (h : BBasic N t x n) (hG : ColorAt N G (t + 1) (x + 1 + n)) :
    UA N (t + 1) (x + 1) n := by
  refine ⟨by have := h.large; omega, ?_⟩
  exact D'D_D (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N G) (Q'' := ColorAt N A)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) hG

theorem C_UAB (hn : 2 < n) (h : CBasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n)) : UAB N (t + 1) (x + 1) n := by
  have d₁ := DD_D' (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N G) (Q'' := ColorAt N B) (R'' := ColorAt N G)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) hn hG₁
  exact ⟨hn, d₁, D_D'D (d₀ := h.second) (d₁ := d₁)
    (P'' := ColorAt N G) (Q'' := ColorAt N A)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) hG₂⟩

theorem A_ZCB (h : ABasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n)) : ZCB N (t + 1) (x + 1) n := by
  have d₁ := DD_D (d₀ := h.first) (d₁ := h.second)
    (P'' := ColorAt N G) (Q'' := ColorAt N C)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) h.large hG₁
  exact ⟨by have := h.large; omega, d₁, D_DD (d₀ := h.second) (d₁ := d₁)
    (P'' := ColorAt N G) (Q'' := ColorAt N B)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) hG₂⟩

theorem B_ZCB (h : BBasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n))
    (hG₃ : ColorAt N G (t + 3) (x + 1 + n)) : ZCB N (t + 2) (x + 1) n := by
  have hu := B_UA h hG₁
  have d₂ := D_DD (d₀ := h.second) (d₁ := hu.diag)
    (P'' := ColorAt N G) (Q'' := ColorAt N C)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) hG₂
  exact ⟨hu.large, d₂, DDD (d₀ := hu.diag) (d₁ := d₂)
    (P'' := ColorAt N G) (Q'' := ColorAt N B)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    GB_G hG₃⟩

theorem C_ZCB (hn : 2 < n) (h : CBasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n))
    (hG₃ : ColorAt N G (t + 3) (x + 1 + n))
    (hG₄ : ColorAt N G (t + 4) (x + 1 + n)) : ZCB N (t + 3) (x + 1) n := by
  have hu := C_UAB hn h hG₁ hG₂
  have d₃ := D'DD (d₀ := hu.first) (d₁ := hu.second)
    (P'' := ColorAt N G) (Q'' := ColorAt N C)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) GC_G hG₃
  exact ⟨by omega, d₃, DDD (d₀ := hu.second) (d₁ := d₃)
    (P'' := ColorAt N G) (Q'' := ColorAt N B)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl)
    GB_G hG₄⟩

theorem ZCB_GLC (hn : 2 < n) (h : ZCB N t x n)
    (hv : Vertical (t + 2) (x + n) n (ColorAt N G)) :
    Diagonal (t + 2) (x + 1) (n - 1) (ColorAt N G) (ColorAt N L) (ColorAt N C) := by
  have d₀ : Diagonal t x (n - 1 + 1) (ColorAt N G) (ColorAt N C) (ColorAt N G) := by
    convert h.first using 1; omega
  have d₁ : Diagonal (t + 1) x (n - 1 + 1) (ColorAt N G) (ColorAt N B) (ColorAt N G) := by
    convert h.second using 1; omega
  apply DDdollar_D (d₀ := d₀) (d₁ := d₁)
    (P'' := ColorAt N G) (Q'' := ColorAt N L) (R'' := ColorAt N C)
    (colorLaw N rfl) (colorLaw N rfl) (colorLaw N rfl) (by omega)
  convert hv 0 (by omega) using 1 ; omega

theorem ZCB_l (hn : 2 < n) (h : ZCB N t x n)
    (hv : Vertical (t + 2) (x + n) n (ColorAt N G)) :
    SemiDiagonal (t + 3) (x + 2) (n - 2) (ColorAt N G) (ColorAt N L) := by
  have d₀ : Diagonal (t + 1) x (n - 2 + 2) (ColorAt N G) (ColorAt N B) (ColorAt N G) := by
    convert h.second using 1; omega
  have d₁ : Diagonal ((t + 1) + 1) (x + 1) (n - 2 + 1)
      (ColorAt N G) (ColorAt N L) (ColorAt N C) := by
    convert ZCB_GLC hn h hv using 1; omega
  apply DD_d (d₀ := d₀) (d₁ := d₁) (P'' := ColorAt N G) (Q'' := ColorAt N L)
    (colorLaw N rfl) (colorLaw N rfl) (by omega)
  convert hv 1 (by omega) using 1 ; omega

theorem ZCB_ll (hn : 3 < n) (h : ZCB N t x n)
    (hv : Vertical (t + 2) (x + n) n (ColorAt N G)) :
    SemiDiagonal (t + 4) (x + 3) (n - 3) (ColorAt N G) (ColorAt N L) := by
  have d₀ : Diagonal (t + 2) (x + 1) (n - 3 + 2)
      (ColorAt N G) (ColorAt N L) (ColorAt N C) := by
    convert ZCB_GLC (by omega) h hv using 1; omega
  have d₁ : SemiDiagonal ((t + 2) + 1) ((x + 1) + 1) (n - 3 + 1)
      (ColorAt N G) (ColorAt N L) := by
    convert ZCB_l (by omega) h hv using 1; omega
  apply Dd_d (d₀ := d₀) (d₁ := d₁) (P'' := ColorAt N G) (Q'' := ColorAt N L)
    (colorLaw N rfl) (colorLaw N rfl) (by omega)
  convert hv 2 (by omega) using 1 ; omega

/-- Every upper half-diagonal is forced by the two preceding ones. -/
theorem ZCB_lll (h : ZCB N t x n)
    (hv : Vertical (t + 2) (x + n) n (ColorAt N G)) :
    ∀ d, 2 ≤ d → d < n →
      SemiDiagonal (t + 1 + d) (x + d) (n - d) (ColorAt N G) (ColorAt N L) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hdn
    by_cases hd₂ : d = 2
    · subst d
      exact ZCB_l (by omega) h hv
    by_cases hd₃ : d = 3
    · subst d
      exact ZCB_ll (by omega) h hv
    have hlarge : 4 ≤ d := by omega
    have d₀ : SemiDiagonal (t + 1 + (d - 2)) (x + (d - 2)) (n - d + 2)
        (ColorAt N G) (ColorAt N L) := by
      convert ih (d - 2) (by omega) (by omega) (by omega) using 1; omega
    have d₁ : SemiDiagonal ((t + 1 + (d - 2)) + 1) ((x + (d - 2)) + 1)
        (n - d + 1) (ColorAt N G) (ColorAt N L) := by
      convert ih (d - 1) (by omega) (by omega) (by omega) using 1 <;> omega
    have hh := dd_d (d₀ := d₀) (d₁ := d₁) (P'' := ColorAt N G) (Q'' := ColorAt N L)
      (colorLaw N rfl) (colorLaw N rfl) (by omega : 0 < n - d)
      (by convert hv (d - 1) (by omega) using 1 <;> omega)
    convert hh using 1 <;> omega

/-- The reflected triangle closes as an actual general/C/quiescent row. -/
theorem ZCB_Ht1 (hn : 2 < n) (h : ZCB N t x n)
    (hv : Vertical (t + 2) (x + n) n (ColorAt N G)) :
    Horizontal1 (t + (n + 1)) x (n - 3) (ColorAt N G) (ColorAt N C) (ColorAt N L) := by
  refine ⟨?_, ?_, ?_⟩
  · convert h.second.bottom using 1; omega
  · convert (ZCB_GLC hn h hv).bottom using 1; omega
  · intro dx hdx
    have hh := ZCB_lll h hv (dx + 2) (by omega) (by omega)
    have hl := hh.rest (n - (dx + 2)) 0 (by omega) (by omega)
    convert hl using 1 <;> omega

theorem A_Vg (h : ABasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n)) :
    Vertical (t + 1 + n) (x + 1) 1 (ColorAt N G) := by
  have hz := A_ZCB h hG₁ hG₂
  intro d hd
  interval_cases d
  · simpa using hz.first.bottom
  · convert hz.second.bottom using 1; omega

theorem B_Vg (h : BBasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n))
    (hG₃ : ColorAt N G (t + 3) (x + 1 + n)) :
    Vertical (t + 1 + n) (x + 1) 2 (ColorAt N G) := by
  have hu := B_UA h hG₁
  have hz := B_ZCB h hG₁ hG₂ hG₃
  intro d hd
  interval_cases d
  · simpa using hu.diag.bottom
  · convert hz.first.bottom using 1; omega
  · convert hz.second.bottom using 1; omega

theorem C_Vg (hn : 2 < n) (h : CBasic N t x n)
    (hG₁ : ColorAt N G (t + 1) (x + 1 + n))
    (hG₂ : ColorAt N G (t + 2) (x + 1 + n))
    (hG₃ : ColorAt N G (t + 3) (x + 1 + n))
    (hG₄ : ColorAt N G (t + 4) (x + 1 + n)) :
    Vertical (t + 1 + n) (x + 1) 3 (ColorAt N G) := by
  have hu := C_UAB hn h hG₁ hG₂
  have hz := C_ZCB hn h hG₁ hG₂ hG₃ hG₄
  intro d hd
  interval_cases d
  · simpa using hu.first.bottom
  · convert hu.second.bottom using 1; omega
  · convert hz.first.bottom using 1; omega
  · convert hz.second.bottom using 1; omega

end TuranUniversality.Computation.Mazoyer
