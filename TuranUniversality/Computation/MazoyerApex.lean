module

public import TuranUniversality.Computation.MazoyerTrapezoid

/-!
# The all-general apex of every Mazoyer double diagonal

Adapted from Jean Duprat's `sommet.v`, LGPL-2.1-or-later.  Source and license
are archived in `docs/reference/mazoyer-duprat-firing-squad/`.

The proof is strong induction on the actual strip width.  The quotient is
explicit in the double-diagonal constructor, so the three residue classes
require no opaque arithmetic or external correctness assertion.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color Geometry

variable {N t x : ℕ}

theorem four_Hg (h : End4 N t x)
    (hv : Vertical (t + 1) (x + 4) 3 (ColorAt N G)) :
    Horizontal (t + 4) x 3 (ColorAt N G) := by
  have hC₂₃ : ColorAt N C (t + 2) (x + 3) :=
    color_step (c := G) h.tail.first h.second (by simpa using hv 0 (by omega))
  have hG₃₂ := GC_G (t + 2) (x + 2) h.tail.second hC₂₃
  have hB₃₃ := GC_dollarB h.tail.second hC₂₃
  have hG₄₀ := h.tail.tail.tail.second
  have hG₄₁ := GBG_dollarG (t + 3) x h.tail.tail.tail.first h.tail.tail.second hG₃₂
  have hG₄₂ := GB_G (t + 3) (x + 2) hG₃₂ hB₃₃
  have hG₄₃ := GBG_dollarG (t + 3) (x + 2) hG₃₂ hB₃₃ (hv 2 (by omega))
  intro d hd
  interval_cases d <;> simp_all

theorem five_Hg (h : End5 N t x)
    (hv : Vertical (t + 1) (x + 5) 4 (ColorAt N G)) :
    Horizontal (t + 5) x 4 (ColorAt N G) := by
  have hA₂₄ : ColorAt N A (t + 2) (x + 4) :=
    color_step (c := G) h.third h.second (by simpa using hv 0 (by omega))
  have hB₃₃ : ColorAt N B (t + 3) (x + 3) := color_step h.tail.first h.fourth hA₂₄
  have hC₃₄ : ColorAt N C (t + 3) (x + 4) := color_step h.fourth hA₂₄ (hv 1 (by omega))
  have hG₄₂ := GB_G (t + 3) (x + 2) h.tail.second hB₃₃
  have hB₄₃ := GBC_dollarB (t + 3) (x + 2) h.tail.second hB₃₃ hC₃₄
  have hG₄₄ : ColorAt N G (t + 4) (x + 4) := color_step hB₃₃ hC₃₄ (hv 2 (by omega))
  have hG₅₀ := h.tail.tail.tail.second
  have hG₅₁ := GBG_dollarG (t + 4) x h.tail.tail.tail.first h.tail.tail.second hG₄₂
  have hG₅₂ := GB_G (t + 4) (x + 2) hG₄₂ hB₄₃
  have hG₅₃ := GBG_dollarG (t + 4) (x + 2) hG₄₂ hB₄₃ hG₄₄
  have hG₅₄ : ColorAt N G (t + 5) (x + 4) := color_step hB₄₃ hG₄₄ (hv 3 (by omega))
  intro d hd
  interval_cases d <;> simp_all

/-- The full arbitrary-width geometric induction. -/
theorem DD_Hg (N n t x : ℕ) (h : DoubleDiagonal N t x n)
    (hv : Vertical (t + 1) (x + n + 1) n (ColorAt N G)) :
    Horizontal (t + n + 1) x n (ColorAt N G) := by
  induction n using Nat.strong_induction_on generalizing t x with
  | h n ih =>
    cases h with
    | four t x h => exact four_Hg h hv
    | five t x h => exact five_Hg h hv
    | a t x q hq hA hd =>
      have hvA : Vertical (t + 1) ((x + (2 * q - 1)) + (q + 2)) (3 * q) (ColorAt N G) := by
        convert hv using 1; omega
      have hvLeft := Ha_Vg hA hvA
      have hLeft : Horizontal (t + 3 * q + 1) x (2 * q - 1) (ColorAt N G) := by
        have hh := ih (2 * q - 1) (by omega) (t + (q + 1)) x hd
          hvLeft
        convert hh using 1; omega
      have hRight : Horizontal (t + 3 * q + 1) (x + (2 * q - 1 + 1)) q (ColorAt N G) := by
        by_cases hq₂ : q = 2
        · subst q
          exact Ha3_Hg hA hvA
        · have hq₃ : 2 < q := by omega
          have hdRight := Ha_DD hq₃ hA hvA
          have hvRight : Vertical (t + 2 * q + 1)
              ((x + (2 * q - 1) + 1) + q + 1) q (ColorAt N G) := by
            have hh := vertical_subset (t' := t + 2 * q + 1) (n' := q) (by omega) (by omega) hv
            convert hh using 1; omega
          have hh := ih q (by omega) (t + 2 * q) (x + (2 * q - 1) + 1) hdRight hvRight
          convert hh using 1 ; omega
      have hh := horizontal_append hLeft hRight
      convert hh using 1; omega
    | b t x q hq hB hd =>
      have hvB : Vertical (t + 1) ((x + 2 * q) + (q + 2)) (3 * q + 1) (ColorAt N G) := by
        convert hv using 1; omega
      have hvLeft := Hb_Vg hB hvB
      have hLeft : Horizontal (t + (3 * q + 1) + 1) x (2 * q) (ColorAt N G) := by
        have hh := ih (2 * q) (by omega) (t + (q + 1)) x hd
          hvLeft
        convert hh using 1; omega
      have hRight : Horizontal (t + (3 * q + 1) + 1) (x + (2 * q + 1)) q (ColorAt N G) := by
        by_cases hq₂ : q = 2
        · subst q
          exact Hb3_Hg hB hvB
        · have hq₃ : 2 < q := by omega
          have hdRight := Hb_DD hq₃ hB hvB
          have hvRight : Vertical (t + (2 * q + 1) + 1)
              ((x + 2 * q + 1) + q + 1) q (ColorAt N G) := by
            have hh := vertical_subset (t' := t + (2 * q + 1) + 1) (n' := q) (by omega) (by omega) hv
            convert hh using 1; omega
          have hh := ih q (by omega) (t + (2 * q + 1)) (x + 2 * q + 1) hdRight hvRight
          convert hh using 1 ; omega
      have hh := horizontal_append hLeft hRight
      convert hh using 1; omega
    | c t x q hq hC hd =>
      have hvC : Vertical (t + 1) ((x + (2 * q + 1)) + (q + 2)) (3 * q + 2) (ColorAt N G) := by
        convert hv using 1; omega
      have hvLeft := Hc_Vg hC hvC
      have hLeft : Horizontal (t + (3 * q + 2) + 1) x (2 * q + 1) (ColorAt N G) := by
        have hh := ih (2 * q + 1) (by omega) (t + (q + 1)) x hd
          hvLeft
        convert hh using 1; omega
      have hRight : Horizontal (t + (3 * q + 2) + 1) (x + ((2 * q + 1) + 1)) q (ColorAt N G) := by
        by_cases hq₁ : q = 1
        · subst q
          exact Hc2_Hg hC hvC
        by_cases hq₂ : q = 2
        · subst q
          exact Hc3_Hg hC hvC
        have hq₃ : 2 < q := by omega
        have hdRight := Hc_DD hq₃ hC hvC
        have hvRight : Vertical (t + (2 * q + 2) + 1)
            ((x + (2 * q + 1) + 1) + q + 1) q (ColorAt N G) := by
          have hh := vertical_subset (t' := t + (2 * q + 2) + 1) (n' := q) (by omega) (by omega) hv
          convert hh using 1; omega
        have hh := ih q (by omega) (t + (2 * q + 2)) (x + (2 * q + 1) + 1) hdRight hvRight
        convert hh using 1 ; omega
      have hh := horizontal_append hLeft hRight
      convert hh using 1; omega

/-- A full row of generals and its actual right sentinel fire together one
step later under the literal table. -/
theorem Hg_Hf {n : ℕ} (hn : 0 < n)
    (h : Horizontal t 0 n (ColorAt N G)) (hr : ColorAt N G t (n + 1)) :
    Horizontal (t + 1) 0 n (ColorAt N F) := by
  intro d hd
  cases d with
  | zero =>
    change state N (t + 1) 0 = F
    have hG₀ : state N t 0 = G := by simpa [ColorAt] using h 0 (by omega)
    have hG₁ : state N t 1 = G := by simpa [ColorAt] using h 1 (by omega)
    rw [state_boundary, hG₀, hG₁]
    rfl
  | succ d =>
    have hl : ColorAt N G t d := by simpa using h d (by omega)
    have hc : ColorAt N G t (d + 1) := by simpa using h (d + 1) hd
    have hr' : ColorAt N G t (d + 2) := by
      by_cases hd' : d + 2 ≤ n
      · simpa using h (d + 2) hd'
      · convert hr using 1; omega
    simpa [transition, choose] using (color_step hl hc hr')

end TuranUniversality.Computation.Mazoyer
