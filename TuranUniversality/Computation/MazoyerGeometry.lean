module

public import TuranUniversality.Computation.MazoyerAutomaton
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.IntervalCases

/-!
# Geometric induction principles for Mazoyer's synchronizer

Adapted from Jean Duprat's `geom.v` and the local-law definitions in `bib.v`.
Original source and LGPL-2.1-or-later license are archived under
`docs/reference/mazoyer-duprat-firing-squad/`.  Every induction principle below
is proved in Lean; the upstream parameter axiom is not imported.

Lengths are inclusive offsets: a horizontal of length `n` contains `n+1`
cells.  Diagonals run from the top right to the bottom left.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer.Geometry

abbrev LocalProp := ℕ → ℕ → Prop

def Law (P Q R T : LocalProp) : Prop :=
  ∀ t x, P t x → Q t (x + 1) → R t (x + 2) → T (t + 1) (x + 1)

def RightLaw (Q R T : LocalProp) : Prop :=
  ∀ t x, Q t x → R t (x + 1) → T (t + 1) x

def Horizontal (t x n : ℕ) (P : LocalProp) : Prop :=
  ∀ d, d ≤ n → P t (x + d)

structure Horizontal0 (t x n : ℕ) (P₀ P : LocalProp) : Prop where
  first : P₀ t x
  rest : Horizontal t (x + 1) n P

structure Horizontal1 (t x n : ℕ) (P₀ P₁ P : LocalProp) : Prop where
  first : P₀ t x
  second : P₁ t (x + 1)
  rest : Horizontal t (x + 2) n P

def Vertical (t x n : ℕ) (P : LocalProp) : Prop :=
  ∀ d, d ≤ n → P (t + d) x

def Triangle (t x n : ℕ) (P : LocalProp) : Prop :=
  ∀ dt dx, dx ≤ n → dt ≤ dx → P (t + dt) (x + dx)

structure Diagonal (t x n : ℕ) (P Q R : LocalProp) : Prop where
  large : 1 < n
  top : P t (x + n)
  interior : ∀ dt dx, 0 < dt → 0 < dx → dt + dx = n → Q (t + dt) (x + dx)
  bottom : R (t + n) x

structure Diagonal' (t x n : ℕ) (P Q' Q R : LocalProp) : Prop where
  large : 2 < n
  top : P t (x + n)
  next : ∀ dx, dx + 1 = n → Q' (t + 1) (x + dx)
  interior : ∀ dt dx, 1 < dt → 0 < dx → dt + dx = n → Q (t + dt) (x + dx)
  bottom : R (t + n) x

structure SemiDiagonal (t x n : ℕ) (P Q : LocalProp) : Prop where
  positive : 0 < n
  top : P t (x + n)
  rest : ∀ dt dx, 0 < dt → dt + dx = n → Q (t + dt) (x + dx)

/-- Induction along the interior of an antidiagonal. -/
theorem antidiagonal_induction (a b n : ℕ) (T : LocalProp)
    (hstart : ∀ dx, b < dx → a + 1 + dx = n → T (a + 1) dx)
    (hmid : ∀ dt dx, a < dt → b < dx → dt + 1 + (dx + 1) = n →
      T dt (dx + 2) → T (dt + 1) (dx + 1))
    (hend : ∀ dt, a < dt → dt + 1 + (b + 1) = n →
      T dt (b + 2) → T (dt + 1) (b + 1)) :
    ∀ dt dx, a < dt → b < dx → dt + dx = n → T dt dx := by
  intro dt
  induction dt with
  | zero => omega
  | succ dt ih =>
    intro dx hdt hdx hn
    by_cases ha : dt = a
    · subst dt
      exact hstart dx hdx hn
    · have hda : a < dt := by omega
      by_cases hb : dx = b + 1
      · subst dx
        exact hend dt hda hn (ih (b + 2) hda (by omega) (by omega))
      · obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
        exact hmid dt dy hda (by omega) hn
          (ih (dy + 2) hda (by omega) (by omega))

theorem diagonal_induction (t x n : ℕ) (P Q R : LocalProp)
    (hn : 1 < n) (htop : P t (x + n))
    (hstart : ∀ dx, dx + 2 = n → P t (x + n) → Q (t + 1) (x + (dx + 1)))
    (hmid : ∀ dt dx, 0 < dt → 0 < dx → dt + 1 + (dx + 1) = n →
      Q (t + dt) (x + (dx + 2)) → Q (t + (dt + 1)) (x + (dx + 1)))
    (hlast : ∀ dt, dt + 2 = n → Q (t + dt) (x + 2) →
      Q (t + (dt + 1)) (x + 1))
    (hbottom : ∀ dt, dt + 1 = n → Q (t + dt) (x + 1) → R (t + n) x) :
    Diagonal t x n P Q R := by
  have hi : ∀ dt dx, 0 < dt → 0 < dx → dt + dx = n →
      Q (t + dt) (x + dx) := by
    apply antidiagonal_induction 0 0 n (fun dt dx => Q (t + dt) (x + dx))
    · intro dx hdx hsum
      obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
      exact hstart dy (by omega) htop
    · exact hmid
    · intro dt _ hsum hprev
      exact hlast dt (by omega) hprev
  refine ⟨hn, htop, hi, ?_⟩
  apply hbottom (n - 1) (by omega)
  exact hi (n - 1) 1 (by omega) (by omega) (by omega)

theorem diagonal'_induction (t x n : ℕ) (P Q' Q R : LocalProp)
    (hn : 2 < n) (htop : P t (x + n))
    (hstart : ∀ dx, dx + 2 = n → P t (x + n) → Q' (t + 1) (x + (dx + 1)))
    (hsecond : ∀ dx, dx + 3 = n → Q' (t + 1) (x + (dx + 2)) →
      Q (t + 2) (x + (dx + 1)))
    (hmid : ∀ dt dx, 1 < dt → 0 < dx → dt + 1 + (dx + 1) = n →
      Q (t + dt) (x + (dx + 2)) → Q (t + (dt + 1)) (x + (dx + 1)))
    (hlast : ∀ dt, dt + 2 = n → Q (t + dt) (x + 2) →
      Q (t + (dt + 1)) (x + 1))
    (hbottom : ∀ dt, dt + 1 = n → Q (t + dt) (x + 1) → R (t + n) x) :
    Diagonal' t x n P Q' Q R := by
  have hnext : ∀ dx, dx + 1 = n → Q' (t + 1) (x + dx) := by
    intro dx hsum
    obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
    exact hstart dy (by omega) htop
  have hi : ∀ dt dx, 1 < dt → 0 < dx → dt + dx = n →
      Q (t + dt) (x + dx) := by
    apply antidiagonal_induction 1 0 n (fun dt dx => Q (t + dt) (x + dx))
    · intro dx hdx hsum
      obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
      exact hsecond dy (by omega) (hnext (dy + 2) (by omega))
    · exact hmid
    · intro dt _ hsum hprev
      exact hlast dt (by omega) hprev
  refine ⟨hn, htop, hnext, hi, ?_⟩
  apply hbottom (n - 1) (by omega)
  exact hi (n - 1) 1 (by omega) (by omega) (by omega)

theorem semiDiagonal_induction (t x n : ℕ) (P Q : LocalProp)
    (hn : 0 < n) (htop : P t (x + n))
    (hstart : ∀ dx, 1 + dx = n → P t (x + n) → Q (t + 1) (x + dx))
    (hstep : ∀ dt dx, 0 < dt → dt + 1 + dx = n →
      Q (t + dt) (x + (dx + 1)) → Q (t + (dt + 1)) (x + dx)) :
    SemiDiagonal t x n P Q := by
  refine ⟨hn, htop, ?_⟩
  intro dt
  induction dt with
  | zero => omega
  | succ dt ih =>
    intro dx hdt hn'
    cases dt with
    | zero => exact hstart dx (by omega) htop
    | succ dt =>
      exact hstep (dt + 1) dx (by omega) hn'
        (ih (dx + 1) (by omega) (by omega))

theorem diagonal_two (P Q : LocalProp) (t x : ℕ)
    (h₀ : P t (x + 2)) (h₁ : Q (t + 1) (x + 1)) (h₂ : P (t + 2) x) :
    Diagonal t x 2 P Q P := by
  refine ⟨by omega, h₀, ?_, h₂⟩
  intro dt dx ht hx hsum
  have ht' : dt = 1 := by omega
  have hx' : dx = 1 := by omega
  subst dt; subst dx
  exact h₁

theorem triangle_induction (t x n : ℕ) (P : LocalProp)
    (hbase : Horizontal t x n P)
    (hstep : ∀ t' x', P t' x' → P t' (x' + 1) → P (t' + 1) (x' + 1)) :
    Triangle t x n P := by
  intro dt
  induction dt with
  | zero => intro dx hdx _; simpa using hbase dx hdx
  | succ dt ih =>
    intro dx hdx hdt
    obtain ⟨dy, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : dx ≠ 0)
    have h := hstep (t + dt) (x + dy)
      (ih dy (by omega) (by omega))
      (by simpa [Nat.add_assoc] using ih (dy + 1) hdx (by omega))
    simpa [Nat.add_assoc] using h

theorem vertical_subset {t t' x n n' : ℕ} {P : LocalProp}
    (ht : t ≤ t') (hn : t' + n' ≤ t + n) (h : Vertical t x n P) :
    Vertical t' x n' P := by
  intro d hd
  have hh := h (t' - t + d) (by omega)
  convert hh using 1; omega

theorem vertical_append {t x n n' : ℕ} {P : LocalProp}
    (h : Vertical t x n P) (h' : Vertical (t + (n + 1)) x n' P) :
    Vertical t x (n + 1 + n') P := by
  intro d hd
  by_cases hdn : d ≤ n
  · exact h d hdn
  · have hh := h' (d - (n + 1)) (by omega)
    convert hh using 1; omega

theorem vertical_pairs {t x n : ℕ} {P : LocalProp}
    (h : ∀ d, d ≤ n → P (t + 2 * d) x ∧ P (t + (2 * d + 1)) x) :
    Vertical t x (2 * n + 1) P := by
  intro d hd
  have heq := Nat.mod_add_div d 2
  have hmod := Nat.mod_lt d (by omega : 0 < 2)
  have hbound : d / 2 ≤ n := by omega
  rcases h (d / 2) hbound with ⟨h₀, h₁⟩
  rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hr | hr
  · convert h₀ using 1; omega
  · convert h₁ using 1; omega

theorem horizontal_append {t x n n' : ℕ} {P : LocalProp}
    (h : Horizontal t x n P) (h' : Horizontal t (x + (n + 1)) n' P) :
    Horizontal t x (n + 1 + n') P := by
  intro d hd
  by_cases hdn : d ≤ n
  · exact h d hdn
  · have hh := h' (d - (n + 1)) (by omega)
    convert hh using 1; omega

theorem horizontal_subset {t x x' n n' : ℕ} {P : LocalProp}
    (hx : x ≤ x') (hn : x' + n' ≤ x + n) (h : Horizontal t x n P) :
    Horizontal t x' n' P := by
  intro d hd
  have hh := h (x' - x + d) (by omega)
  convert hh using 1; omega

end TuranUniversality.Computation.Mazoyer.Geometry
