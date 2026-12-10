module

public import TuranUniversality.Computation.MazoyerGeometry

/-!
# Diagonal superposition for the Mazoyer transition geometry

Adapted from Jean Duprat's `constr.v`, under LGPL-2.1-or-later.  Exact source,
provenance and license are in `docs/reference/mazoyer-duprat-firing-squad/`.
The hypotheses are elementary radius-one laws.  Applications to the concrete
automaton discharge each such law by its actual six-state transition table.
-/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer.Geometry

variable {t x n : ℕ} {P Q R P' Q' R' P'' Q'' R'' : LocalProp}

/-- Two successive diagonals determine the following one. -/
theorem DDD
    (hPP : Law P Q' P'' Q'') (hQP : Law Q Q' P'' Q'')
    (hPQ : Law P Q' Q'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 2) (x + n)) : Diagonal (t + 2) x n P'' Q'' P'' := by
  apply diagonal_induction _ _ _ _ _ _ d₀.large htop
  · intro dx heq _
    have hc : Q' (t + 2) (x + (dx + 1)) := by
      simpa [Nat.add_assoc] using d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 2) (x + (dx + 2)) := by simpa [heq] using htop
    by_cases hdx : dx = 0
    · subst dx
      have hl : P (t + 2) x := by convert d₀.bottom using 1; omega
      simpa [Nat.add_assoc] using hPP (t + 2) x hl hc hr
    · have hl := d₀.interior 2 dx (by omega) (by omega) (by omega)
      simpa [Nat.add_assoc] using hQP (t + 2) (x + dx) hl
        (by simpa [Nat.add_assoc] using hc) (by simpa [Nat.add_assoc] using hr)
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 2 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) dx (by omega) hdx (by omega)
    have hc : Q' (t + 2 + dt) ((x + dx) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 2 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hl : P (t + 2 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 2 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 2 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 2 + dt) x hc hprev using 1; omega

/-- A special first interior colour on the old left diagonal only matters
if it is actually read by a radius-one window.  Here all reads occur later. -/
theorem D'DD
    (hQP : Law Q Q' P'' Q'') (hPQ : Law P Q' Q'' Q'')
    (hQQ : Law Q Q' Q'' Q'') (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal' t x n P R Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 2) (x + n)) : Diagonal (t + 2) x n P'' Q'' P'' := by
  apply diagonal_induction _ _ _ _ _ _ (by have := d₀.large; omega) htop
  · intro dx heq _
    have hd : 0 < dx := by have := d₀.large; omega
    have hl := d₀.interior 2 dx (by omega) hd (by omega)
    have hc : Q' (t + 2) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + dx) + 2) := by simpa [Nat.add_assoc, heq] using htop
    simpa [Nat.add_assoc] using hQP (t + 2) (x + dx) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 2 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) dx (by omega) hdx (by omega)
    have hc : Q' (t + 2 + dt) ((x + dx) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 2 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hl : P (t + 2 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 2 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 2 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 2 + dt) x hc hprev using 1; omega

/-- A distinguished first cell propagates into the first cell of the next
diagonal; every later cell uses the uniform interior law. -/
theorem D'DD'
    (hQP : Law Q Q' P'' R'') (hPR : Law P Q' R'' Q'')
    (hQR : Law Q Q' R'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' Q'') (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal' t x n P R Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 2) (x + n)) : Diagonal' (t + 2) x n P'' R'' Q'' P'' := by
  apply diagonal'_induction _ _ _ _ _ _ _ d₀.large htop
  · intro dx heq _
    have hd : 0 < dx := by have := d₀.large; omega
    have hl := d₀.interior 2 dx (by omega) hd (by omega)
    have hc : Q' (t + 2) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + dx) + 2) := by simpa [Nat.add_assoc, heq] using htop
    simpa [Nat.add_assoc] using hQP (t + 2) (x + dx) hl hc hr
  · intro dx heq hprev
    have hc : Q' (t + 3) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.interior 2 (dx + 1) (by omega) (by omega) (by omega)
    have hr : R'' (t + 3) ((x + dx) + 2) := by simpa [Nat.add_assoc] using hprev
    by_cases hdx : dx = 0
    · subst dx
      have hl : P (t + 3) x := by convert d₀.bottom using 1; omega
      simpa [Nat.add_assoc] using hPR (t + 3) x hl (by simpa using hc) (by simpa using hr)
    · have hl := d₀.interior 3 dx (by omega) (by omega) (by omega)
      simpa [Nat.add_assoc] using hQR (t + 3) (x + dx) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 2 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) dx (by omega) hdx (by omega)
    have hc : Q' (t + 2 + dt) ((x + dx) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 2 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hl : P (t + 2 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 2 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 2 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 2 + dt) x hc hprev using 1; omega

/-- The second old diagonal may instead carry the distinguished first cell. -/
theorem DD'D
    (hRP : Law Q R' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' Q'') (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal' (t + 1) x n P' R' Q' P')
    (htop : P'' (t + 2) (x + n)) : Diagonal (t + 2) x n P'' Q'' P'' := by
  apply diagonal_induction _ _ _ _ _ _ d₀.large htop
  · intro dx heq _
    have hd : 0 < dx := by have := d₁.large; omega
    have hl := d₀.interior 2 dx (by omega) hd (by omega)
    have hc : R' (t + 2) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.next (dx + 1) (by omega)
    have hr : P'' (t + 2) ((x + dx) + 2) := by simpa [Nat.add_assoc, heq] using htop
    simpa [Nat.add_assoc] using hRP (t + 2) (x + dx) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 2 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) dx (by omega) hdx (by omega)
    have hc : Q' (t + 2 + dt) ((x + dx) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 2 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hd : 1 < dt + 1 := by have := d₁.large; omega
    have hl : P (t + 2 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 hd (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 2 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 2 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 2 + dt) x hc hprev using 1; omega

/-- A diagonal displaced one cell to the right, with a distinguished first
interior cell. -/
theorem DD_D'
    (hQP : Law Q P' P'' R'') (hQR : Law Q Q' R'' Q'')
    (hQQ : Law Q Q' Q'' Q'') (hPQ : Law P Q' Q'' P'')
    (hn : 2 < n)
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 1) (x + 1 + n)) :
    Diagonal' (t + 1) (x + 1) n P'' R'' Q'' P'' := by
  apply diagonal'_induction _ _ _ _ _ _ _ hn htop
  · intro dx heq _
    have hl := d₀.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hc : P' (t + 1) ((x + (dx + 1)) + 1) := by convert d₁.top using 1; omega
    have hr : P'' (t + 1) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 1) (x + (dx + 1)) hl hc hr
  · intro dx heq hprev
    have hl := d₀.interior 2 (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior 1 (dx + 2) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQR (t + 2) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior dt (dx + 2) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : Q (t + 1 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + 1) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior dt 2 (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + 1) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 1 + dt) (x + 1) := by
      exact d₁.interior dt 1 (by omega) (by omega) (by omega)
    convert hPQ (t + 1 + dt) x hl hc
      (by simpa [Nat.add_assoc] using hprev) using 1; omega

/-- Rightward propagation from a same-time distinguished neighbouring diagonal. -/
theorem D_D'D
    (hRP : Law Q R' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPP : Law P P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal' t (x + 1) n P' R' Q' P')
    (htop : P'' (t + 1) (x + 1 + n)) :
    Diagonal (t + 1) (x + 1) n P'' Q'' P'' := by
  apply diagonal_induction _ _ _ _ _ _ d₀.large htop
  · intro dx heq _
    have hl := d₀.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hc : R' (t + 1) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.next (dx + 1) (by omega)
    have hr : P'' (t + 1) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hRP (t + 1) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hn := d₁.large
    have hl : Q (t + 1 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + 1) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + 1) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc : P' (t + 1 + dt) (x + 1) := by convert d₁.bottom using 1; omega
    convert hPP (t + 1 + dt) x hl hc
      (by simpa [Nat.add_assoc] using hprev) using 1; omega

/-- Extend the length by one while advancing the old pair of diagonals. -/
theorem DD_Ddollar
    (hQP : Law Q P' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' Q'') (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 1) (x + (n + 1))) :
    Diagonal (t + 1) x (n + 1) P'' Q'' P'' := by
  have hn := d₀.large
  apply diagonal_induction _ _ _ _ _ _ (by omega) htop
  · intro dx heq _
    have hl := d₀.interior 1 dx (by omega) (by omega) (by omega)
    have hc : P' (t + 1) ((x + dx) + 1) := by convert d₁.top using 1; omega
    have hr : P'' (t + 1) ((x + dx) + 2) := by convert htop using 1; omega
    simpa [Nat.add_assoc] using hQP (t + 1) (x + dx) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) dx (by omega) hdx (by omega)
    have hc : Q' (t + 1 + dt) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.interior dt (dx + 1) hdt (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 1 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc := d₁.interior dt 1 (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 1 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 1 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 1 + dt) x hc hprev using 1; omega

/-- The next diagonal in an extended-length strip. -/
theorem D_DDdollar
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' Q'') (hR : RightLaw P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal t x (n + 1) P' Q' P')
    (htop : P'' (t + 1) (x + (n + 1))) :
    Diagonal (t + 1) x (n + 1) P'' Q'' P'' := by
  have hn := d₀.large
  apply diagonal_induction _ _ _ _ _ _ (by omega) htop
  · intro dx heq _
    have hl := d₀.interior 1 dx (by omega) (by omega) (by omega)
    have hc : Q' (t + 1) ((x + dx) + 1) := by
      simpa [Nat.add_assoc] using d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 1) ((x + dx) + 2) := by convert htop using 1; omega
    simpa [Nat.add_assoc] using hQP (t + 1) (x + dx) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + dx) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) dx (by omega) hdx (by omega)
    have hc : Q' (t + 1 + dt) ((x + dx) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hQQ (t + 1 + dt) (x + dx) hl hc
      (by simpa [Nat.add_assoc] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 1 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa [Nat.add_assoc] using hPQ (t + 1 + dt) x hl hc hprev
  · intro dt heq hprev
    have hc : P' (t + 1 + dt) x := by convert d₁.bottom using 1; omega
    convert hR (t + 1 + dt) x hc hprev using 1; omega

/-- Rightward propagation when the old left diagonal has a special first cell. -/
theorem D'D_D
    (hRP : Law R P' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' P'')
    (d₀ : Diagonal' t x n P R Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 1) (x + 1 + n)) :
    Diagonal (t + 1) (x + 1) n P'' Q'' P'' := by
  have hn := d₀.large
  apply diagonal_induction _ _ _ _ _ _ (by omega) htop
  · intro dx heq _
    have hl := d₀.next (dx + 1) (by omega)
    have hc : P' (t + 1) ((x + (dx + 1)) + 1) := by convert d₁.top using 1; omega
    have hr : P'' (t + 1) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hRP (t + 1) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior dt (dx + 2) hdt (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : Q (t + 1 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + 1) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior dt 2 (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + 1) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc := d₁.interior dt 1 (by omega) (by omega) (by omega)
    convert hPQ (t + 1 + dt) x hl hc
      (by simpa [Nat.add_assoc] using hprev) using 1; omega

/-- Rightward propagation from two same-time ordinary diagonals. -/
theorem D_DD
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPP : Law P P' Q'' P'')
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal t (x + 1) n P' Q' P')
    (htop : P'' (t + 1) (x + 1 + n)) :
    Diagonal (t + 1) (x + 1) n P'' Q'' P'' := by
  apply diagonal_induction _ _ _ _ _ _ d₀.large htop
  · intro dx heq _
    have hl := d₀.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 1) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 1) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 1) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 1 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : Q (t + 1 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    have hc : Q' (t + 1 + dt) ((x + 1) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 1 + dt) (x + 1) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : P (t + 1 + dt) x := by convert d₀.bottom using 1; omega
    have hc : P' (t + 1 + dt) (x + 1) := by convert d₁.bottom using 1; omega
    convert hPP (t + 1 + dt) x hl hc
      (by simpa [Nat.add_assoc] using hprev) using 1; omega

/-- An ordinary interior also satisfies the distinguished-first-cell format
when that distinguished colour is unchanged. -/
theorem Diagonal.toPrime (d : Diagonal t x n P Q R) (hn : 2 < n) :
    Diagonal' t x n P Q Q R := by
  refine ⟨hn, d.top, ?_, ?_, d.bottom⟩
  · intro dx heq
    exact d.interior 1 dx (by omega) (by omega) (by omega)
  · intro dt dx hdt hdx heq
    exact d.interior dt dx (by omega) hdx heq

theorem DD_D
    (hQP : Law Q P' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' P'') (hn : 2 < n)
    (d₀ : Diagonal t x n P Q P) (d₁ : Diagonal (t + 1) x n P' Q' P')
    (htop : P'' (t + 1) (x + 1 + n)) :
    Diagonal (t + 1) (x + 1) n P'' Q'' P'' :=
  D'D_D hQP hQQ hPQ (d₀.toPrime hn) d₁ htop

/-- Shortening a strip moves its bottom endpoint one cell to the right. -/
theorem DDdollar_D
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'')
    (hPQ : Law P Q' Q'' R'') (hn : 1 < n)
    (d₀ : Diagonal t x (n + 1) P Q P) (d₁ : Diagonal (t + 1) x (n + 1) P' Q' P')
    (htop : P'' (t + 2) (x + 1 + n)) :
    Diagonal (t + 2) (x + 1) n P'' Q'' R'' := by
  apply diagonal_induction _ _ _ _ _ _ hn htop
  · intro dx heq _
    have hl := d₀.interior 2 (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior 1 (dx + 2) (by omega) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 2) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt hdx heq hprev
    have hl : Q (t + 2 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 2) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 2 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : Q (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) 1 (by omega) (by omega) (by omega)
    have hc : Q' (t + 2 + dt) ((x + 1) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 2 (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 2 + dt) (x + 1) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)
  · intro dt heq hprev
    have hl : P (t + 2 + dt) x := by convert d₀.bottom using 1; omega
    have hc : Q' (t + 2 + dt) (x + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) 1 (by omega) (by omega) (by omega)
    convert hPQ (t + 2 + dt) x hl hc
      (by simpa [Nat.add_assoc] using hprev) using 1; omega

/-- Two shortened diagonals generate a shorter half-diagonal. -/
theorem DD_d
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'') (hn : 0 < n)
    (d₀ : Diagonal t x (n + 2) P Q R)
    (d₁ : Diagonal (t + 1) (x + 1) (n + 1) P' Q' R')
    (htop : P'' (t + 2) (x + 2 + n)) :
    SemiDiagonal (t + 2) (x + 2) n P'' Q'' := by
  apply semiDiagonal_induction _ _ _ _ _ hn htop
  · intro dx heq _
    have hl := d₀.interior 2 (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior 1 (dx + 1) (by omega) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 2) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt heq hprev
    have hl : Q (t + 2 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.interior (dt + 1) (dx + 1) (by omega) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 2 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)

theorem Dd_d
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'') (hn : 0 < n)
    (d₀ : Diagonal t x (n + 2) P Q R)
    (d₁ : SemiDiagonal (t + 1) (x + 1) (n + 1) P' Q')
    (htop : P'' (t + 2) (x + 2 + n)) :
    SemiDiagonal (t + 2) (x + 2) n P'' Q'' := by
  apply semiDiagonal_induction _ _ _ _ _ hn htop
  · intro dx heq _
    have hl := d₀.interior 2 (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.rest 1 (dx + 1) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 2) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt heq hprev
    have hl : Q (t + 2 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.interior (dt + 2) (dx + 1) (by omega) (by omega) (by omega)
    have hc : Q' (t + 2 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.rest (dt + 1) (dx + 1) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 2 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)

theorem dd_d
    (hQP : Law Q Q' P'' Q'') (hQQ : Law Q Q' Q'' Q'') (hn : 0 < n)
    (d₀ : SemiDiagonal t x (n + 2) P Q)
    (d₁ : SemiDiagonal (t + 1) (x + 1) (n + 1) P' Q')
    (htop : P'' (t + 2) (x + 2 + n)) :
    SemiDiagonal (t + 2) (x + 2) n P'' Q'' := by
  apply semiDiagonal_induction _ _ _ _ _ hn htop
  · intro dx heq _
    have hl := d₀.rest 2 (dx + 1) (by omega) (by omega)
    have hc : Q' (t + 2) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.rest 1 (dx + 1) (by omega) (by omega)
    have hr : P'' (t + 2) ((x + (dx + 1)) + 2) := by convert htop using 1; omega
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQP (t + 2) (x + (dx + 1)) hl hc hr
  · intro dt dx hdt heq hprev
    have hl : Q (t + 2 + dt) (x + (dx + 1)) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₀.rest (dt + 2) (dx + 1) (by omega) (by omega)
    have hc : Q' (t + 2 + dt) ((x + (dx + 1)) + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        d₁.rest (dt + 1) (dx + 1) (by omega) (by omega)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hQQ (t + 2 + dt) (x + (dx + 1)) hl hc
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hprev)

end TuranUniversality.Computation.Mazoyer.Geometry
