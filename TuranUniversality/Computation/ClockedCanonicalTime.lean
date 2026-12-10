module

public import TuranUniversality.Computation.ClockedInputPositions
public import TuranUniversality.Computation.ClockedDeterminism

/-!
# Every complete actual history has the canonical true-machine dimensions

The first verification stage is found in the actual finite history.  Its
preceding running rows are decoded into an exact TM0 trace.  The two local
clock heads therefore equal its genuine first halting time; the prescribed
input and the proved synchronizer then determine both spatial and temporal
dimensions.  No canonical-width or initial-configuration assumption appears.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing FunctionalTrace
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Locate the exact work prefix and verification suffix in any complete
actual four-phase history. -/
theorem trace_work_split (M : TM0.Machine Γ Λ) {n H : ℕ}
    (rows : Fin (H + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last H)).phase = .terminal)
    (hstep : ∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ)) :
    ∃ k : ℕ, ∃ hk : k + 2 < H,
      (∀ t : Fin (k + 1), (rows ⟨t.val + 1, by omega⟩).phase = .running) ∧
      (rows ⟨k + 2, by omega⟩).phase = .verification ∧ H = k + 2 + 2 * (n + 1) := by
  have hH : 0 < H := by
    by_contra hnot
    have heq : Fin.last H = (0 : Fin (H + 1)) := Fin.ext (by omega)
    rw [heq, h0] at hlast
    cases hlast
  let IsVerification (s : ℕ) : Prop :=
    ∃ hs : s < H, (rows ⟨s, by omega⟩).phase = .verification
  have hex : ∃ s, IsVerification s := by
    let t : Fin H := ⟨H - 1, by omega⟩
    have ht : t.succ = Fin.last H := Fin.ext (by dsimp [t]; omega)
    have he := evolution_into_terminal M (hstep t 0) (by simpa [ht, Frame.phase] using hlast)
    exact ⟨H - 1, by dsimp [IsVerification]; exact ⟨by omega, he⟩⟩
  let s := Nat.find hex
  obtain ⟨hs, hsv⟩ := Nat.find_spec hex
  change s < H at hs
  change (rows (⟨s, by omega⟩ : Fin (H + 1))).phase = .verification at hsv
  have hspos : 0 < s := by
    by_contra hnot
    have heq : (⟨s, by omega⟩ : Fin (H + 1)) = 0 := Fin.ext (show s = 0 by omega)
    rw [heq, h0] at hsv
    cases hsv
  let prev : Fin H := ⟨s - 1, by omega⟩
  have hprev : prev.succ = (⟨s, by omega⟩ : Fin (H + 1)) := Fin.ext (by dsimp [prev]; omega)
  have hcases := evolution_into_verification M (hstep prev 0) (by simpa [hprev, Frame.phase] using hsv)
  have hsource : (rows prev.castSucc).phase = .running := by
    rcases hcases with hrun | hver
    · exact hrun
    · have hmin : ¬IsVerification (s - 1) := Nat.find_min hex (by omega)
      exact (hmin ⟨by omega, hver⟩).elim
  have hs2 : 2 ≤ s := by
    by_contra hnot
    have hprev0 : prev.castSucc = (0 : Fin (H + 1)) := Fin.ext (by dsimp [prev]; omega)
    rw [hprev0, h0] at hsource
    cases hsource
  have hbefore (t : Fin (H + 1)) (ht0 : 0 < t.val) (hts : t.val < s) :
      (rows t).phase = .running := by
    cases hp : (rows t).phase with
    | initial =>
      have he := (trace_initial_phase_iff rows h0 hstep t).mp hp
      have hv := congrArg Fin.val he
      simp only [Fin.val_zero] at hv
      omega
    | running => rfl
    | verification =>
      have hmin : ¬IsVerification t.val := Nat.find_min hex hts
      exact (hmin ⟨by omega, hp⟩).elim
    | terminal =>
      have he := (trace_terminal_phase_iff rows hlast hstep t).mp hp
      have hv := congrArg Fin.val he
      simp only [Fin.val_last] at hv
      omega
  let suffix : Fin (H - s + 1) → Frame M n := fun t => rows ⟨s + t.val, by omega⟩
  have hlaunch : (rows prev.castSucc).FullStep (suffix 0) := by
    have heq : prev.succ = (⟨s + (0 : Fin (H - s + 1)).val, by omega⟩ : Fin (H + 1)) := by
      apply Fin.ext
      dsimp [prev]
      omega
    simpa only [suffix, heq] using hstep prev
  have hsuffix (t : Fin (H - s)) : (suffix t.castSucc).FullStep (suffix t.succ) := by
    let t' : Fin H := ⟨s + t.val, by omega⟩
    have ht0 : t'.castSucc = (⟨s + t.castSucc.val, by omega⟩ : Fin (H + 1)) := rfl
    have ht1 : t'.succ = (⟨s + t.succ.val, by omega⟩ : Fin (H + 1)) :=
      Fin.ext (by change (s + t.val) + 1 = s + (t.val + 1); omega)
    simpa only [suffix, ht0, ht1] using hstep t'
  have hs0 : (suffix 0).phase = .verification := by
    simpa only [suffix, Fin.val_zero, Nat.add_zero] using hsv
  have hslast : (suffix (Fin.last (H - s))).phase = .terminal := by
    have heq : (⟨s + (Fin.last (H - s)).val, by omega⟩ : Fin (H + 1)) = Fin.last H :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    simpa only [suffix, heq] using hlast
  have htime := verification_duration M (rows prev.castSucc) suffix hsource hs0 hlaunch hsuffix hslast
  refine ⟨s - 2, by omega, ?_, ?_, by omega⟩
  · intro t
    apply hbefore ⟨t.val + 1, by omega⟩
    · change 0 < t.val + 1
      omega
    · change t.val + 1 < s
      have := t.isLt
      omega
  · have heq : (⟨s - 2 + 2, by omega⟩ : Fin (H + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (by change s - 2 + 2 = s; omega)
    simpa only [heq] using hsv

/-- Canonical dimensions are read from every actual complete history.
`k` is the actual first halting time of the ordinary TM0 machine on `input`.
The wall-inclusive width is `n+2`, while `n` is the interior work width. -/
theorem trace_canonical_data (M : TM0.Machine Γ Λ) (input : List Γ) {n H : ℕ}
    (rows : Fin (H + 1) → Frame M n)
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last H)).phase = .terminal)
    (hstep : ∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ))
    (hvalid : StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static)) :
    ∃ k z, Run (TM0.step M) k (TM0.init input) z ∧ TM0.step M z = none ∧
      (rows 0).leftRemaining = k ∧ (rows 0).rightRemaining = k ∧
      n = 2 * (k + 1) + input.length ∧ H = k + 2 + 2 * (n + 1) := by
  obtain ⟨k, hk, hphase, hver, hheight⟩ := trace_work_split M rows h0 hlast hstep
  let workRows : Fin (k + 1) → Frame M n := fun t => rows ⟨t.val + 1, by omega⟩
  have hwork (t : Fin (k + 1)) : (workRows t).phase = .running := hphase t
  have hworkStep (t : Fin k) : (workRows t.castSucc).FullStep (workRows t.succ) :=
    hstep ⟨t.val + 1, by omega⟩
  let finish : Frame M n := rows ⟨k + 2, by omega⟩
  have hfinish : finish.phase = .verification := hver
  have hlaunch : (workRows (Fin.last k)).FullStep finish := hstep ⟨k + 1, by omega⟩
  have hinit : (rows 0).FullStep (workRows 0) := hstep ⟨0, by omega⟩
  obtain ⟨hl, hr, hrun, hterm⟩ := running_trace_time M workRows hwork hworkStep finish hfinish hlaunch
  have hcfg := (rows 0).initial_window_toCfg input h0 (hwork 0) hinit hvalid
  rw [hcfg] at hrun
  have hpositions := (rows 0).initial_positions h0 hinit
  have hl0 : (rows 0).leftRemaining = k := by
    simpa only [Frame.leftRemaining, hpositions.1] using hl
  have hr0 : (rows 0).rightRemaining = k := by
    simpa only [Frame.rightRemaining, hpositions.2] using hr
  have hw := (rows 0).initial_width_from_clocks input h0 hvalid
  rw [hl0, hr0] at hw
  exact ⟨k, _, hrun, hterm, hl0, hr0, by omega, hheight⟩

end TuranUniversality.Computation.ClockedLocalSystem
