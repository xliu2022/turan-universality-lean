module

public import TuranUniversality.Computation.ClockedCyclicHistory

/-!
# A unique actual seed removes horizontal covering multiplicity

The local grammar permits a circle to repeat its primitive wall block.
This file does not confuse such a cover with a primitive cylinder.  It
uses an actual uniqueness statement about seed positions modulo the
observed circle width, and proves that a wall interval then occupies the
whole circle.  The canonical computation is read from the local checks.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem.CyclicHistory

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
  {M : TM0.Machine Γ Λ} {input : List Γ} {W H : ℕ}
  (A : CyclicHistory M input W H)

/-- Actual eligible seed vertices are unique on the whole observed circle. -/
def UniqueSeed : Prop :=
  ∀ i j, seed (A.row 0 i) = true → seed (A.row 0 j) = true → i % W = j % W

variable {offset n : ℕ} (I : A.Interval offset n)

include I in
/-- A wall block cannot wrap past the same left wall before its right wall. -/
theorem interval_width_le : n + 2 ≤ W := by
  by_contra hnot
  have hlt : W < n + 2 := by omega
  let i : Fin (n + 2) := ⟨W, hlt⟩
  have hl : ((A.wallFrame I 0).label i).label = .leftWall := by
    change (A.row 0 (offset + W)).label = .leftWall
    rw [A.periodic]
    exact I.left
  have hz := ((A.wallFrame I 0).label_left_iff i).mp hl
  change W = 0 at hz
  have hw := A.width_pos
  omega

include I in
/-- The horizontal grammar starts the next wall block immediately after
the present right wall. -/
theorem next_left : (A.row 0 (offset + (n + 2))).label = .leftWall := by
  have hh := (horizontal_project M (A.horizontal 0 (offset + n + 1))).2.2.2
  change LocalSystem.Horizontal M (A.row 0 (offset + n + 1)).label _ at hh
  rw [I.right] at hh
  simpa only [project, Nat.add_assoc, Nat.reduceAdd] using CausalLocalSystem.rightWall_successor hh

include I in
/-- The full circle has exactly the primitive width once its actual
eligible seed is unique.  Repeated wall blocks are explicitly excluded
by seed uniqueness, not by a hidden single-wall premise. -/
theorem primitive_width (hunique : A.UniqueSeed) : n + 2 = W := by
  have hle := A.interval_width_le I
  obtain ⟨n', J⟩ := A.interval_of_left (offset + (n + 2)) (A.next_left I)
  obtain ⟨hn, _, heq⟩ := A.intervals_unique I A J
  cases hn
  have heq' : A.wallFrame I = A.wallFrame J := eq_of_heq heq
  let p := LocalSystem.centerIndex (A.wallFrame I 0).workPosition
  have hs : seed ((A.wallFrame I 0).label p) = true :=
    ((A.wallFrame I 0).seed_iff (A.wallFrame_initial I) p).mpr rfl
  have hs' : seed ((A.wallFrame J 0).label p) = true := by rw [← heq']; exact hs
  change seed (A.row 0 (offset + p.val)) = true at hs
  change seed (A.row 0 (offset + (n + 2) + p.val)) = true at hs'
  have hmod := hunique _ _ hs hs'
  have hcong : Nat.ModEq W ((offset + p.val) + 0) ((offset + p.val) + (n + 2)) := by
    simpa [Nat.ModEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmod
  have hdiv : W ∣ n + 2 := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.add_left_cancel' (offset + p.val) hcong).symm)
  exact Nat.le_antisymm hle (Nat.le_of_dvd (by omega) hdiv)

/-- Every actual single-seed cyclic history has its own full primitive
wall representation.  The represented states are the original states. -/
theorem primitive_of_unique_seed (hseed : seed (A.row 0 0) = true)
    (hunique : A.UniqueSeed) :
    ∃ offset n, ∃ I : A.Interval offset n, n + 2 = W ∧
      (A.wallFrame I 0).phase = .initial ∧
      (A.wallFrame I (Fin.last H)).phase = .terminal ∧
      (∀ t : Fin H, (A.wallFrame I t.castSucc).FullStep (A.wallFrame I t.succ)) ∧
      StaticInput.Valid input (List.ofFn (A.wallFrame I 0).projectFrame.toFrame.static) := by
  obtain ⟨offset, n, I⟩ := A.interval_of_seed hseed
  exact ⟨offset, n, I, A.primitive_width I hunique, A.wallFrame_initial I,
    A.wallFrame_terminal I, A.wallFrame_fullStep I, A.wallFrame_valid I⟩

end TuranUniversality.Computation.ClockedLocalSystem.CyclicHistory
