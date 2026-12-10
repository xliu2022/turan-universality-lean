module

public import TuranUniversality.Computation.ClockedVerification

/-!
# Every complete product wall history has enough actual verification time

The verification suffix is located from the concrete four-phase table.
Neither its starting time nor its duration is assumed.  Its exact duration
is then read from the proved finite firing-squad automaton.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem evolution_into_terminal (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (h : Evolution M l a r b) (hb : b.phase = .terminal) : a.phase = .verification := by
  have he := h.2
  cases hp : a.phase with
  | initial => simp [AuxiliaryEvolution, hp, hb] at he
  | running => simp [AuxiliaryEvolution, hp, hb] at he
  | verification => rfl
  | terminal => simp [AuxiliaryEvolution, hp] at he

theorem evolution_into_verification (M : TM0.Machine Γ Λ) {l a r b : State Γ Λ}
    (h : Evolution M l a r b) (hb : b.phase = .verification) :
    a.phase = .running ∨ a.phase = .verification := by
  have he := h.2
  cases hp : a.phase with
  | initial => simp [AuxiliaryEvolution, hp, hb] at he
  | running => exact Or.inl rfl
  | verification => exact Or.inr rfl
  | terminal => simp [AuxiliaryEvolution, hp] at he

/-- The first verification stage and its exact remaining time are forced
by any actual initial-to-terminal wall history. -/
theorem trace_verification_suffix (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ)) :
    ∃ s : ℕ, 0 < s ∧ s < T ∧ T = s + 2 * (n + 1) := by
  have hT : 0 < T := by
    by_contra hnot
    have heq : Fin.last T = (0 : Fin (T + 1)) := Fin.ext (by omega)
    rw [heq, h0] at hlast
    cases hlast
  let IsVerification (s : ℕ) : Prop :=
    ∃ hs : s < T, (rows ⟨s, by omega⟩).phase = .verification
  have hex : ∃ s, IsVerification s := by
    let t : Fin T := ⟨T - 1, by omega⟩
    have ht : t.succ = Fin.last T := Fin.ext (by dsimp [t]; omega)
    have he := evolution_into_terminal M (hstep t 0) (by simpa [ht, Frame.phase] using hlast)
    exact ⟨T - 1, by dsimp [IsVerification]; exact ⟨by omega, he⟩⟩
  let s := Nat.find hex
  obtain ⟨hs, hsv⟩ := Nat.find_spec hex
  change s < T at hs
  change (rows (⟨s, by omega⟩ : Fin (T + 1))).phase = .verification at hsv
  have hspos : 0 < s := by
    by_contra hnot
    have heq : (⟨s, by omega⟩ : Fin (T + 1)) = 0 := Fin.ext (show s = 0 by omega)
    change (rows (⟨s, by omega⟩ : Fin (T + 1))).phase = .verification at hsv
    rw [heq, h0] at hsv
    cases hsv
  let prev : Fin T := ⟨s - 1, by omega⟩
  have hprev : prev.succ = (⟨s, by omega⟩ : Fin (T + 1)) := Fin.ext (by dsimp [prev]; omega)
  have hcases := evolution_into_verification M (hstep prev 0) (by simpa [hprev, Frame.phase] using hsv)
  have hsource : (rows prev.castSucc).phase = .running := by
    rcases hcases with hrun | hver
    · exact hrun
    · have hmin : ¬IsVerification (s - 1) := Nat.find_min hex (by omega)
      exact (hmin ⟨by omega, hver⟩).elim
  let suffix : Fin (T - s + 1) → Frame M n := fun t => rows ⟨s + t.val, by omega⟩
  have hlaunch : (rows prev.castSucc).FullStep (suffix 0) := by
    have heq : prev.succ = (⟨s + (0 : Fin (T - s + 1)).val, by omega⟩ : Fin (T + 1)) := by
      apply Fin.ext
      dsimp [prev]
      omega
    simpa only [suffix, heq] using hstep prev
  have hsuffix (t : Fin (T - s)) : (suffix t.castSucc).FullStep (suffix t.succ) := by
    let t' : Fin T := ⟨s + t.val, by omega⟩
    have ht0 : t'.castSucc = (⟨s + t.castSucc.val, by omega⟩ : Fin (T + 1)) := rfl
    have ht1 : t'.succ = (⟨s + t.succ.val, by omega⟩ : Fin (T + 1)) :=
      Fin.ext (by change (s + t.val) + 1 = s + (t.val + 1); omega)
    simpa only [suffix, ht0, ht1] using hstep t'
  have hs0 : (suffix 0).phase = .verification := by simpa only [suffix, Fin.val_zero, Nat.add_zero] using hsv
  have hslast : (suffix (Fin.last (T - s))).phase = .terminal := by
    have heq : (⟨s + (Fin.last (T - s)).val, by omega⟩ : Fin (T + 1)) = Fin.last T :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    simpa only [suffix, heq] using hlast
  have htime := verification_duration M (rows prev.castSucc) suffix hsource hs0 hlaunch hsuffix hslast
  exact ⟨s, hspos, hs, by omega⟩

/-- A complete actual wall history, including the two real wall positions,
is at least as tall as its spatial wall interval. -/
theorem trace_height_ge_width (M : TM0.Machine Γ Λ) {n T : ℕ}
    (rows : Fin (T + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last T)).phase = .terminal)
    (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ)) : n + 2 ≤ T := by
  obtain ⟨s, hs, _, ht⟩ := trace_verification_suffix M rows h0 hlast hstep
  omega

end TuranUniversality.Computation.ClockedLocalSystem
