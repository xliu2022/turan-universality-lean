module

public import TuranUniversality.Computation.MazoyerReflection
public import TuranUniversality.Computation.MazoyerVertical

/-!
# Trapezoids bounded by a vertical line of generals

Adapted from Jean Duprat's `trapeze.v`, LGPL-2.1-or-later; provenance and
license are archived in `docs/reference/mazoyer-duprat-firing-squad/`.
The shared reflected-row lemmas expose the actual finite colour rows used by
the subsequent shrinking recursion.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

variable {N t x q : ℕ}

theorem H2_Hg (h : Horizontal1 t x 0 (ColorAt N G) (ColorAt N C) (ColorAt N L))
    (hv : Vertical t (x + 3) 2 (ColorAt N G)) :
    Horizontal (t + 2) x 2 (ColorAt N G) := by
  have hL : ColorAt N L t (x + 2) := by simpa using h.rest 0 (by omega)
  have hG₁₀ := GC_G t x h.first h.second
  have hB₁₁ := GC_dollarB h.first h.second
  have hG₁₂ : ColorAt N G (t + 1) (x + 2) := color_step (c := G) h.second hL (by simpa using hv 0 (by omega))
  have hG₂₀ := GB_G (t + 1) x hG₁₀ hB₁₁
  have hG₂₁ := GBG_dollarG (t + 1) x hG₁₀ hB₁₁ hG₁₂
  have hG₂₂ : ColorAt N G (t + 2) (x + 2) := color_step hB₁₁ hG₁₂ (hv 1 (by omega))
  intro d hd
  interval_cases d <;> simp_all

theorem A_reflected_row (h : ABasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q) (ColorAt N G)) :
    Horizontal1 (t + (q + 3)) (x + 1) (q - 2) (ColorAt N G) (ColorAt N C) (ColorAt N L) := by
  have hq : 2 ≤ q := by have := h.large; omega
  have hz := A_ZCB h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
  have hv' : Vertical ((t + 1) + 2) ((x + 1) + (q + 1)) (q + 1) (ColorAt N G) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (vertical_subset (t' := t + 3) (n' := q + 1) (by omega) (by omega) hv)
  have hh := ZCB_Ht1 (by omega) hz hv'
  convert hh using 1 <;> omega

theorem B_reflected_row (h : BBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 1) (ColorAt N G)) :
    Horizontal1 (t + (q + 4)) (x + 1) (q - 2) (ColorAt N G) (ColorAt N C) (ColorAt N L) := by
  have hq : 2 ≤ q := by have := h.large; omega
  have hz := B_ZCB h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
    (by convert hv 2 (by omega) using 1 ; omega)
  have hv' : Vertical ((t + 2) + 2) ((x + 1) + (q + 1)) (q + 1) (ColorAt N G) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (vertical_subset (t' := t + 4) (n' := q + 1) (by omega) (by omega) hv)
  have hh := ZCB_Ht1 (by omega) hz hv'
  convert hh using 1 <;> omega

theorem C_reflected_row (hq : 2 ≤ q) (h : CBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 2) (ColorAt N G)) :
    Horizontal1 (t + (q + 5)) (x + 1) (q - 2) (ColorAt N G) (ColorAt N C) (ColorAt N L) := by
  have hz := C_ZCB (by omega) h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
    (by convert hv 2 (by omega) using 1 ; omega)
    (by convert hv 3 (by omega) using 1 ; omega)
  have hv' : Vertical ((t + 3) + 2) ((x + 1) + (q + 1)) (q + 1) (ColorAt N G) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (vertical_subset (t' := t + 5) (n' := q + 1) (by omega) (by omega) hv)
  have hh := ZCB_Ht1 (by omega) hz hv'
  convert hh using 1 <;> omega

theorem Ha_Vg (h : ABasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q) (ColorAt N G)) :
    Vertical (t + (q + 2)) (x + 1) (2 * q - 1) (ColorAt N G) := by
  have hq : 2 ≤ q := by have := h.large; omega
  have hfirst := A_Vg h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
  have htail := Ht1_VV (A_reflected_row h hv)
  have hh := vertical_append hfirst
    (by convert htail using 1 ; omega)
  convert hh using 1 <;> omega

theorem Hb_Vg (h : BBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 1) (ColorAt N G)) :
    Vertical (t + (q + 2)) (x + 1) (2 * q) (ColorAt N G) := by
  have hq : 2 ≤ q := by have := h.large; omega
  have hfirst := B_Vg h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
    (by convert hv 2 (by omega) using 1 ; omega)
  have htail := Ht1_VV (B_reflected_row h hv)
  have hh := vertical_append hfirst
    (by convert htail using 1 ; omega)
  convert hh using 1 <;> omega

/-- The exceptional C strip of length two is checked from its actual colour
equations; no numerical simulation theorem is used. -/
theorem Hc2_end (h : CBasic N t x 2)
    (hv : Vertical (t + 1) (x + 3) 5 (ColorAt N G)) :
    Vertical (t + 3) (x + 1) 3 (ColorAt N G) ∧
      Horizontal (t + 6) (x + 1) 1 (ColorAt N G) := by
  have hC₁ : ColorAt N C (t + 1) (x + 1) := h.first.interior 1 1 (by omega) (by omega) rfl
  have hC₂ : ColorAt N C (t + 2) (x + 1) := h.second.interior 1 1 (by omega) (by omega) rfl
  have hG₂₂ : ColorAt N G (t + 2) (x + 2) := color_step (c := G) hC₁ h.second.top (by simpa using hv 0 (by omega))
  have hG₃₁ : ColorAt N G (t + 3) (x + 1) := color_step h.first.bottom hC₂ hG₂₂
  have hA₃₂ : ColorAt N A (t + 3) (x + 2) := color_step hC₂ hG₂₂ (hv 1 (by omega))
  have hG₄₁ := GA_G (t + 3) (x + 1) hG₃₁ hA₃₂
  have hC₄₂ := GA_dollarC hG₃₁ hA₃₂
  have hG₅₁ := GC_G (t + 4) (x + 1) hG₄₁ hC₄₂
  have hB₅₂ := GC_dollarB hG₄₁ hC₄₂
  have hG₆₁ := GB_G (t + 5) (x + 1) hG₅₁ hB₅₂
  have hG₆₂ := GBG_dollarG (t + 5) (x + 1) hG₅₁ hB₅₂ (hv 4 (by omega))
  constructor
  · intro d hd
    interval_cases d <;> simp_all
  · intro d hd
    interval_cases d <;> simp_all

theorem Hc2_Vg (h : CBasic N t x 2)
    (hv : Vertical (t + 1) (x + 3) 5 (ColorAt N G)) :
    Vertical (t + 3) (x + 1) 3 (ColorAt N G) := (Hc2_end h hv).1

theorem Hc2_Hg (h : CBasic N t x 2)
    (hv : Vertical (t + 1) (x + 3) 5 (ColorAt N G)) :
    Horizontal (t + 6) (x + 1) 1 (ColorAt N G) := (Hc2_end h hv).2

theorem Hc_Vg (h : CBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 2) (ColorAt N G)) :
    Vertical (t + (q + 2)) (x + 1) (2 * q + 1) (ColorAt N G) := by
  have hq : 1 ≤ q := by have := h.large; omega
  by_cases hq₁ : q = 1
  · subst q
    exact Hc2_Vg h hv
  have hq₂ : 2 ≤ q := by omega
  have hfirst := C_Vg (by omega) h
    (by convert hv 0 (by omega) using 1 ; omega)
    (by convert hv 1 (by omega) using 1 ; omega)
    (by convert hv 2 (by omega) using 1 ; omega)
    (by convert hv 3 (by omega) using 1 ; omega)
  have htail := Ht1_VV (C_reflected_row hq₂ h hv)
  have hh := vertical_append hfirst
    (by convert htail using 1 ; omega)
  convert hh using 1 <;> omega

theorem Ha3_Hg (h : ABasic N t x 3)
    (hv : Vertical (t + 1) (x + 4) 6 (ColorAt N G)) :
    Horizontal (t + 7) (x + 1) 2 (ColorAt N G) := by
  have hr := A_reflected_row (q := 2) h hv
  exact H2_Hg hr (vertical_subset (by omega) (by omega) hv)

theorem Hb3_Hg (h : BBasic N t x 3)
    (hv : Vertical (t + 1) (x + 4) 7 (ColorAt N G)) :
    Horizontal (t + 8) (x + 1) 2 (ColorAt N G) := by
  have hr := B_reflected_row (q := 2) h hv
  exact H2_Hg hr (vertical_subset (by omega) (by omega) hv)

theorem Hc3_Hg (h : CBasic N t x 3)
    (hv : Vertical (t + 1) (x + 4) 8 (ColorAt N G)) :
    Horizontal (t + 9) (x + 1) 2 (ColorAt N G) := by
  have hr := C_reflected_row (q := 2) (by omega) h hv
  exact H2_Hg hr (vertical_subset (by omega) (by omega) hv)

theorem Ha_DD (hq : 2 < q) (h : ABasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q) (ColorAt N G)) :
    DoubleDiagonal N (t + 2 * q) (x + 1) q := by
  have hh := Ht1_DD (A_reflected_row h hv) (q - 3) (by omega)
  convert hh using 1 <;> omega

theorem Hb_DD (hq : 2 < q) (h : BBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 1) (ColorAt N G)) :
    DoubleDiagonal N (t + (2 * q + 1)) (x + 1) q := by
  have hh := Ht1_DD (B_reflected_row h hv) (q - 3) (by omega)
  convert hh using 1 <;> omega

theorem Hc_DD (hq : 2 < q) (h : CBasic N t x (q + 1))
    (hv : Vertical (t + 1) (x + (q + 2)) (3 * q + 2) (ColorAt N G)) :
    DoubleDiagonal N (t + (2 * q + 2)) (x + 1) q := by
  have hh := Ht1_DD (C_reflected_row (by omega) h hv) (q - 3) (by omega)
  convert hh using 1 <;> omega

end TuranUniversality.Computation.Mazoyer
