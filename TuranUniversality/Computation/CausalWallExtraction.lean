module

public import TuranUniversality.Computation.CausalLocalSystem

/-! # Actual wall segments forced by a seed on a finite horizontal cycle

The Start record carried by a seed cannot lie in a wall-free cyclic word:
its horizontal successor lies strictly after Start in the static grammar,
and that part of the grammar cannot return to Start before a right wall.
This extracts a genuine wall interval from the local table and periodicity,
without assuming a well-formed frame as an additional input.
-/

@[expose] public section

namespace TuranUniversality.Computation.CausalLocalSystem

open Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem seed_isStart {s : State Γ Λ} (h : seed s = true) : LocalSystem.IsStart s.2 := by
  rcases s with ⟨stage, label⟩
  cases stage <;> cases label with
  | leftWall => simp [seed] at h
  | rightWall => simp [seed] at h
  | cell static dynamic => cases static <;> simp_all [seed, LocalSystem.IsStart]

def AfterStart : LocalSystem.Label Γ Λ → Prop
  | .cell (.input _) _ | .cell .finish _ | .cell .after _ => True
  | _ => False

omit [Inhabited Γ] [Inhabited Λ] in
theorem afterStart_not_start {a : LocalSystem.Label Γ Λ} (h : AfterStart a) :
    ¬ LocalSystem.IsStart a := by
  cases a with
  | leftWall => exact h.elim
  | rightWall => exact h.elim
  | cell s d => cases s <;> simp_all [AfterStart, LocalSystem.IsStart]

theorem start_successor {M : TM0.Machine Γ Λ} {a b : LocalSystem.Label Γ Λ}
    (h : LocalSystem.Horizontal M a b) (ha : LocalSystem.IsStart a) : AfterStart b := by
  cases a with
  | leftWall => exact ha.elim
  | rightWall => exact ha.elim
  | cell s d =>
    cases s with
    | before => exact ha.elim
    | input x => exact ha.elim
    | finish => exact ha.elim
    | after => exact ha.elim
    | start x =>
      cases b with
      | leftWall => exact h.2.2.elim
      | rightWall => exact h.2.2.1.elim
      | cell s' d' =>
        cases s' <;> simp_all [LocalSystem.Horizontal, LocalSystem.HorizontalCore,
          StaticInput.Adjacent, AfterStart]

theorem afterStart_successor {M : TM0.Machine Γ Λ} {a b : LocalSystem.Label Γ Λ}
    (h : LocalSystem.Horizontal M a b) (ha : AfterStart a) :
    AfterStart b ∨ b = .rightWall := by
  cases a with
  | leftWall => exact ha.elim
  | rightWall => exact ha.elim
  | cell s d =>
    cases s with
    | before => exact ha.elim
    | start x => exact ha.elim
    | input x | finish | after =>
      cases b with
      | leftWall => exact h.2.2.elim
      | rightWall => exact Or.inr rfl
      | cell s' d' =>
        left
        cases s' <;> simp_all [LocalSystem.Horizontal, LocalSystem.HorizontalCore,
          StaticInput.Adjacent, AfterStart]

theorem rightWall_successor {M : TM0.Machine Γ Λ} {b : LocalSystem.Label Γ Λ}
    (h : LocalSystem.Horizontal M .rightWall b) : b = .leftWall := by
  cases b with
  | leftWall => rfl
  | rightWall => exact h.2.2.elim
  | cell s d => exact h.2.2.elim

theorem leftWall_successor {M : TM0.Machine Γ Λ} {b : LocalSystem.Label Γ Λ}
    (h : LocalSystem.Horizontal M .leftWall b) : ∃ s d, b = .cell s d := by
  cases b with
  | leftWall => exact h.2.2.elim
  | rightWall => exact h.2.2.elim
  | cell s d => exact ⟨s, d, rfl⟩

theorem cell_successor {M : TM0.Machine Γ Λ} {s d} {b : LocalSystem.Label Γ Λ}
    (h : LocalSystem.Horizontal M (.cell s d) b) :
    (∃ s' d', b = .cell s' d') ∨ b = .rightWall := by
  cases b with
  | leftWall => exact h.2.2.elim
  | rightWall => exact Or.inr rfl
  | cell s' d' => exact Or.inl ⟨s', d', rfl⟩

/-- A genuine Start on a finite legal horizontal cycle forces a right
wall.  This is the place where the false wall-free terminal construction
is excluded for a seeded component. -/
theorem rightWall_of_start (M : TM0.Machine Γ Λ) (row : ℕ → State Γ Λ)
    (W : ℕ) (hW : 0 < W) (hperiod : ∀ i, row (i + W) = row i)
    (hh : ∀ i, Horizontal M (row i) (row (i + 1)))
    (hs : LocalSystem.IsStart (row 0).2) : ∃ i : ℕ, (row i).2 = .rightWall := by
  by_contra hnot
  have hafter (i : ℕ) : AfterStart (row (i + 1)).2 := by
    induction i with
    | zero => exact start_successor (hh 0).2.2.2 hs
    | succ i ih =>
      rcases afterStart_successor (hh (i + 1)).2.2.2 ih with h | h
      · exact h
      · exact (hnot ⟨i + 1 + 1, h⟩).elim
  have ha := hafter (W - 1)
  have heq : W - 1 + 1 = 0 + W := by omega
  rw [heq, hperiod] at ha
  exact afterStart_not_start ha hs

/-- The actual first right wall after an actual left wall cuts out a
finite positive-length interval whose intermediate cells are all interior. -/
theorem wall_interval (M : TM0.Machine Γ Λ) (row : ℕ → State Γ Λ)
    (W : ℕ) (hW : 0 < W) (hperiod : ∀ i, row (i + W) = row i)
    (hh : ∀ i, Horizontal M (row i) (row (i + 1)))
    (offset : ℕ) (hl : (row offset).2 = .leftWall) :
    ∃ n : ℕ, 0 < n ∧ (row (offset + n + 1)).2 = .rightWall ∧
      ∀ i : Fin n, ∃ s d, (row (offset + i.val + 1)).2 = .cell s d := by
  classical
  have hfirst : ∃ s d, (row (offset + 1)).2 = .cell s d := by
    have h := (hh offset).2.2.2
    rw [hl] at h
    exact leftWall_successor h
  have hex : ∃ n : ℕ, (row (offset + n + 1)).2 = .rightWall := by
    by_contra hnot
    have hcell (i : ℕ) : ∃ s d, (row (offset + i + 1)).2 = .cell s d := by
      induction i with
      | zero => simpa using hfirst
      | succ i ih =>
        obtain ⟨s, d, hs⟩ := ih
        have h := (hh (offset + i + 1)).2.2.2
        rw [hs] at h
        rcases cell_successor h with hc | hr
        · simpa only [Nat.add_assoc] using hc
        · exact (hnot ⟨i + 1, by simpa only [Nat.add_assoc] using hr⟩).elim
    obtain ⟨s, d, hs⟩ := hcell (W - 1)
    have heq : offset + (W - 1) + 1 = offset + W := by omega
    rw [heq, hperiod, hl] at hs
    cases hs
  let n := Nat.find hex
  have hn : (row (offset + n + 1)).2 = .rightWall := Nat.find_spec hex
  have hmin : ∀ i, i < n → (row (offset + i + 1)).2 ≠ .rightWall :=
    fun i hi => Nat.find_min hex hi
  have hpos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := by omega
    obtain ⟨s, d, hs⟩ := hfirst
    simp [hn0, hs] at hn
  refine ⟨n, hpos, hn, ?_⟩
  have hcells (i : ℕ) (hi : i < n) :
      ∃ s d, (row (offset + i + 1)).2 = .cell s d := by
    induction i with
    | zero => simpa using hfirst
    | succ i ih =>
      obtain ⟨s, d, hs⟩ := ih (by omega)
      have h := (hh (offset + i + 1)).2.2.2
      rw [hs] at h
      rcases cell_successor h with hc | hr
      · simpa only [Nat.add_assoc] using hc
      · exact (hmin (i + 1) hi (by simpa only [Nat.add_assoc] using hr)).elim
  exact fun i => hcells i.val i.isLt

/-- Seed, periodicity and the actual horizontal table supply all frame
geometry needed by the finite-machine soundness theorem. -/
theorem wall_interval_of_seed (M : TM0.Machine Γ Λ) (row : ℕ → State Γ Λ)
    (W : ℕ) (hW : 0 < W) (hperiod : ∀ i, row (i + W) = row i)
    (hh : ∀ i, Horizontal M (row i) (row (i + 1))) (hs : seed (row 0) = true) :
    ∃ offset n : ℕ, 0 < n ∧ (row offset).2 = .leftWall ∧
      (row (offset + n + 1)).2 = .rightWall ∧
      ∀ i : Fin n, ∃ s d, (row (offset + i.val + 1)).2 = .cell s d := by
  obtain ⟨i, hi⟩ := rightWall_of_start M row W hW hperiod hh (seed_isStart hs)
  have hl : (row (i + 1)).2 = .leftWall := by
    have h := (hh i).2.2.2
    rw [hi] at h
    exact rightWall_successor h
  obtain ⟨n, hn, hr, hc⟩ := wall_interval M row W hW hperiod hh (i + 1) hl
  exact ⟨i + 1, n, hn, hl, hr, hc⟩

end TuranUniversality.Computation.CausalLocalSystem
