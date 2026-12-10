module

public import TuranUniversality.Computation.ClockedPrimitiveHistory
public import Mathlib.Data.Nat.Periodic

/-!
# Exact state readback after fixing the actual seed at column zero

Once the actual unique seed has removed covering multiplicity, the whole
original row agrees pointwise with the canonical wall frame rotated by
its genuine Start column.  This is an equality of full product states,
including the frozen input, work tape, both clocks, and synchronizer.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem.CyclicHistory

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
  {M : TM0.Machine Γ Λ} {input : List Γ} {W H : ℕ}
  (A : CyclicHistory M input W H)

theorem row_eq_of_mod (t : Fin (H + 1)) {i j : ℕ} (h : i % W = j % W) :
    A.row t i = A.row t j := by
  have hp : Function.Periodic (A.row t) W := A.periodic t
  exact (hp.map_mod_nat i).symm.trans ((congrArg (A.row t) h).trans (hp.map_mod_nat j))

variable {offset n : ℕ} (I : A.Interval offset n)

/-- The actual circle, whose actual seed is at zero, is exactly its
primitive history in the same orientation. -/
theorem rotated_wallFrame_eq (hseed : seed (A.row 0 0) = true) (hunique : A.UniqueSeed)
    (t : Fin (H + 1)) (i : Fin (n + 2)) :
    rotatedLabel (A.wallFrame I) t i = A.row t i.val := by
  have hw := A.primitive_width I hunique
  let p := seedIndex (A.wallFrame I)
  have hs : seed ((A.wallFrame I 0).label p) = true :=
    ((A.wallFrame I 0).seed_iff (A.wallFrame_initial I) p).mpr rfl
  change seed (A.row 0 (offset + p.val)) = true at hs
  have hshift : (offset + p.val) % W = 0 := by
    simpa only [Nat.zero_mod] using hunique _ _ hs hseed
  change A.row t (offset + (i + p).val) = A.row t i.val
  apply A.row_eq_of_mod t
  simp only [Fin.val_add, hw]
  calc
    (offset + (i.val + p.val) % W) % W = (offset + (i.val + p.val)) % W := by
      simp only [Nat.add_mod, Nat.mod_mod]
    _ = ((offset + p.val) + i.val) % W := by congr 1; omega
    _ = i.val % W := by rw [Nat.add_mod, hshift]; simp

include I in
/-- The physical height dominates the entire actual horizontal circle,
after the actual anchor has excluded horizontal covers. -/
theorem width_le_height (hunique : A.UniqueSeed) : W ≤ H := by
  rw [← A.primitive_width I hunique]
  exact trace_height_ge_width M (A.wallFrame I) (A.wallFrame_initial I)
    (A.wallFrame_terminal I) (A.wallFrame_fullStep I)

end TuranUniversality.Computation.ClockedLocalSystem.CyclicHistory
