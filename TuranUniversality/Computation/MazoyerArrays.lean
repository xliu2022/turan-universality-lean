module

public import TuranUniversality.Computation.MazoyerSynchronization

/-! # The proved synchronizer on finite arrays and exact finite trace duration -/

@[expose] public section

namespace TuranUniversality.Computation.Mazoyer

open Color

def arrayInitial (N : ℕ) (i : Fin (N + 1)) : Color := if i.val = 0 then G else L

def arrayUpdate {N : ℕ} (row : Fin (N + 1) → Color) (i : Fin (N + 1)) : Color :=
  transition
    (if hi : i.val = 0 then L else row ⟨i.val - 1, by omega⟩)
    (row i)
    (if hi : i.val + 1 < N + 1 then row ⟨i.val + 1, hi⟩ else G)

def finiteArray (N t : ℕ) (i : Fin (N + 1)) : Color := cell (finiteRow N t) i.val

theorem finiteArray_initial (N : ℕ) : finiteArray N 0 = arrayInitial N := by
  funext i
  cases hi : i.val with
  | zero => simp [finiteArray, finiteRow, finiteInitial, cell, arrayInitial, hi]
  | succ k =>
    have hk : k < N := by have := i.isLt; omega
    simp [finiteArray, finiteRow, finiteInitial, cell, arrayInitial, hi, hk]

theorem finiteArray_step (N t : ℕ) : finiteArray N (t + 1) = arrayUpdate (finiteArray N t) := by
  funext i
  unfold finiteArray arrayUpdate
  rw [cell_finiteRow_step N t i.val (by omega)]
  congr 1
  · by_cases hi : i.val = 0
    · simp [hi, leftCell]
    · rw [dite_eq_right hi]
      change leftCell L (finiteRow N t) i.val = cell (finiteRow N t) (i.val - 1)
      have heq : i.val = (i.val - 1) + 1 := by omega
      conv_lhs => rw [heq]
      rfl
  · by_cases hi : i.val + 1 < N + 1
    · simp [hi]
    · have heq : i.val + 1 = N + 1 := by omega
      simp [heq, cell_right_exterior]

theorem array_trace_eq (N T : ℕ) (rows : Fin (T + 1) → Fin (N + 1) → Color)
    (h0 : rows 0 = arrayInitial N)
    (hstep : ∀ t : Fin T, rows t.succ = arrayUpdate (rows t.castSucc)) :
    ∀ t : Fin (T + 1), rows t = finiteArray N t.val := by
  intro t
  refine Fin.induction (h0.trans (finiteArray_initial N).symm) (fun j ih => ?_) t
  rw [hstep j, ih]
  exact (finiteArray_step N j.val).symm

/-- Any actual array trajectory whose nonfinal rows have not fired and whose
last row has fired has the exact universal synchronization duration. -/
theorem array_trace_duration (N T : ℕ) (hN : 2 < N)
    (rows : Fin (T + 1) → Fin (N + 1) → Color)
    (h0 : rows 0 = arrayInitial N)
    (hstep : ∀ t : Fin T, rows t.succ = arrayUpdate (rows t.castSucc))
    (hbefore : ∀ t : Fin T, rows t.castSucc 0 ≠ F)
    (hlast : rows (Fin.last T) 0 = F) : T = 2 * N := by
  have heq := array_trace_eq N T rows h0 hstep
  have hsync := synchronizes N hN
  apply le_antisymm
  · by_contra hnot
    have ht : 2 * N < T := by omega
    have hf := hbefore ⟨2 * N, ht⟩
    rw [heq] at hf
    exact hf (hsync.1 0 (by omega))
  · by_contra hnot
    have ht : T < 2 * N := by omega
    rw [heq] at hlast
    exact hsync.2 T ht 0 (by omega) hlast

end TuranUniversality.Computation.Mazoyer
