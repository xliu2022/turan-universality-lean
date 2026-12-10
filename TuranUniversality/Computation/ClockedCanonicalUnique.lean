module

public import TuranUniversality.Computation.ClockedCanonicalTime
public import TuranUniversality.Computation.ClockedInitialUniqueness

/-!
# Full canonical uniqueness of accepted clocked histories

Every actual accepted wall history on the specified input has the same true
first halting time, width, height, initial state, and every subsequent label.
The canonical seed rotation is unique as well.  Different dimensions are
compared using heterogeneous equality only after proving their equalities;
no machine-correctness, canonical-history, or arbitrary-frame premise is used.
-/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing FunctionalTrace
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem trace_unique_of_initial (M : TM0.Machine Γ Λ) {n H : ℕ}
    (rows rows' : Fin (H + 1) → Frame M n) (h0 : rows 0 = rows' 0)
    (hstep : ∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ))
    (hstep' : ∀ t : Fin H, (rows' t.castSucc).FullStep (rows' t.succ)) : rows = rows' := by
  funext t
  refine Fin.induction h0 (fun j ih => ?_) t
  have h := hstep j
  rw [ih] at h
  exact Frame.fullStep_deterministic h (hstep' j)

/-- Full R2 uniqueness: arbitrary actual accepted wall histories for the
same exact input have the same dimensions and exactly the same decorated
states in every cell, including all work, clock and firing-squad records. -/
theorem canonical_trace_unique (M : TM0.Machine Γ Λ) (input : List Γ)
    {n n' H H' : ℕ} (rows : Fin (H + 1) → Frame M n) (rows' : Fin (H' + 1) → Frame M n')
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last H)).phase = .terminal)
    (hstep : ∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ))
    (hvalid : StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static))
    (h0' : (rows' 0).phase = .initial) (hlast' : (rows' (Fin.last H')).phase = .terminal)
    (hstep' : ∀ t : Fin H', (rows' t.castSucc).FullStep (rows' t.succ))
    (hvalid' : StaticInput.Valid input (List.ofFn (rows' 0).projectFrame.toFrame.static)) :
    n = n' ∧ H = H' ∧ HEq rows rows' := by
  obtain ⟨k, z, hrun, hhalt, hleft, hright, hwidth, hheight⟩ :=
    trace_canonical_data M input rows h0 hlast hstep hvalid
  obtain ⟨k', z', hrun', hhalt', hleft', hright', hwidth', hheight'⟩ :=
    trace_canonical_data M input rows' h0' hlast' hstep' hvalid'
  have hk : k = k' := (hrun.terminal_unique hhalt hrun' hhalt').1
  rw [← hk] at hleft' hright' hwidth' hheight'
  have hn : n = n' := hwidth.trans hwidth'.symm
  have hH : H = H' := by omega
  refine ⟨hn, hH, ?_⟩
  cases hn
  cases hH
  have hs : (rows 0).projectFrame.toFrame.static = (rows' 0).projectFrame.toFrame.static := by
    apply List.ofFn_inj.mp
    rw [(rows 0).initial_static_canonical input k h0 hvalid hleft hright,
      (rows' 0).initial_static_canonical input k h0' hvalid' hleft' hright']
  have hi : rows 0 = rows' 0 := (rows 0).initial_unique (rows' 0) h0 h0' hs
  exact heq_of_eq (trace_unique_of_initial M rows rows' hi hstep hstep')

/-- In the seed-at-column-zero coordinates used by the physical core, two
arbitrary accepting wall histories agree at every actual position as well. -/
theorem canonical_rotated_trace_unique (M : TM0.Machine Γ Λ) (input : List Γ)
    {n n' H H' : ℕ} (rows : Fin (H + 1) → Frame M n) (rows' : Fin (H' + 1) → Frame M n')
    (h0 : (rows 0).phase = .initial) (hlast : (rows (Fin.last H)).phase = .terminal)
    (hstep : ∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ))
    (hvalid : StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static))
    (h0' : (rows' 0).phase = .initial) (hlast' : (rows' (Fin.last H')).phase = .terminal)
    (hstep' : ∀ t : Fin H', (rows' t.castSucc).FullStep (rows' t.succ))
    (hvalid' : StaticInput.Valid input (List.ofFn (rows' 0).projectFrame.toFrame.static)) :
    n = n' ∧ H = H' ∧ HEq (rotatedLabel rows) (rotatedLabel rows') := by
  obtain ⟨hn, hH, heq⟩ := canonical_trace_unique M input rows rows' h0 hlast hstep hvalid
    h0' hlast' hstep' hvalid'
  refine ⟨hn, hH, ?_⟩
  cases hn
  cases hH
  have hrows : rows = rows' := eq_of_heq heq
  rw [hrows]

end TuranUniversality.Computation.ClockedLocalSystem
