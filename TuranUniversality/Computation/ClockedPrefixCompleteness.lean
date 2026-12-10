module

public import TuranUniversality.Computation.ClockedTraceConstruction

/-! # Exact local prefix checks for the constructed halting history -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedLocalSystem

open Turing Cellular

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

namespace Frame

/-- Exact static-input validity implies every literal bounded prefix check
on the full horizontal cycle.  The prefix length forces it to stay inside
the same wall interval. -/
theorem prefix_of_valid {M : TM0.Machine Γ Λ} {n : ℕ} (F : Frame M n)
    (input : List Γ) (hv : StaticInput.Valid input (List.ofFn F.projectFrame.toFrame.static)) :
    ∀ i : Fin (n + 2), LocalSystem.IsStart (F.label i).label →
      ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
        LocalSystem.staticPart (F.label ((finRotate (n + 2))^[j] i)).label =
          (CausalLocalSystem.inputSymbols input)[j]? := by
  intro i hi
  by_cases h0 : i.val = 0
  · have he : i = 0 := Fin.ext h0
    rw [he, F.left_wall] at hi
    exact hi.elim
  · by_cases hn : i.val = n + 1
    · have he : i = Fin.last (n + 1) := Fin.ext hn
      rw [he, F.right_wall] at hi
      exact hi.elim
    · let a : Fin n := ⟨i.val - 1, by omega⟩
      have he : i = LocalSystem.centerIndex a := by
        apply Fin.ext
        simp only [LocalSystem.centerIndex, a]
        omega
      rw [he, F.cell_at] at hi
      cases ha : F.projectFrame.toFrame.static a with
      | before => simp [ha, LocalSystem.IsStart] at hi
      | input x => simp [ha, LocalSystem.IsStart] at hi
      | finish => simp [ha, LocalSystem.IsStart] at hi
      | after => simp [ha, LocalSystem.IsStart] at hi
      | start x =>
        have hstart : (List.ofFn F.projectFrame.toFrame.static)[a.val]? = some (.start x) := by
          rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact a.isLt),
            List.getElem_ofFn]
          exact congrArg some ha
        have hprefix := (StaticInput.prefixCheck_positions input _).mp hv.2 a.val x hstart
        have hfit : a.val + (CausalLocalSystem.inputSymbols input).length ≤ n := by
          have hlen := hprefix.length_le
          simp only [List.length_drop, List.length_ofFn] at hlen
          change a.val + (StaticInput.inputWord input ++ [StaticInput.Symbol.finish]).length ≤ n
          have := a.isLt
          omega
        intro j hj
        have hij : a.val + j < n := by omega
        have hrot : (finRotate (n + 2))^[j] i = LocalSystem.centerIndex ⟨a.val + j, hij⟩ := by
          rw [he, finRotate_iterate_of_lt _ _ (by simp only [LocalSystem.centerIndex]; omega)]
          apply Fin.ext
          simp only [LocalSystem.centerIndex]
          omega
        rw [hrot, F.cell_at]
        change some (F.projectFrame.toFrame.static ⟨a.val + j, hij⟩) = _
        have hj' : j < (StaticInput.inputWord input ++ [StaticInput.Symbol.finish]).length := hj
        have hget := (List.prefix_iff_getElem?.mp hprefix) j hj'
        rw [List.getElem?_drop,
          List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hij),
          List.getElem_ofFn] at hget
        simpa only [CausalLocalSystem.inputSymbols, List.getElem?_eq_getElem hj'] using hget

end Frame

/-- The actual product alphabet is complete for every nonempty ordinary
input, including its real finite local prefix table. -/
theorem exists_full_trace_of_halts (M : TM0.Machine Γ Λ) (input : List Γ)
    (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom) :
    ∃ n H : ℕ, 0 < H ∧ ∃ rows : Fin (H + 1) → Frame M n,
      (rows 0).phase = .initial ∧ (rows (Fin.last H)).phase = .terminal ∧
      (∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ)) ∧
      StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static) ∧
      (∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
        ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
          LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
            (CausalLocalSystem.inputSymbols input)[j]?) := by
  obtain ⟨n, H, hH, rows, h0, hlast, hstep, hvalid⟩ :=
    ClockedFrameConstruction.exists_trace_of_halts M input hinput hhalts
  exact ⟨n, H, hH, rows, h0, hlast, hstep, hvalid, (rows 0).prefix_of_valid input hvalid⟩

/-- Both directions refer to the real finite product transition table;
there is no supplied simulation or finite-history-existence premise. -/
theorem halts_iff_full_trace (M : TM0.Machine Γ Λ) (input : List Γ) (hinput : input ≠ []) :
    (TM0.eval M input).Dom ↔
      ∃ n H : ℕ, 0 < H ∧ ∃ rows : Fin (H + 1) → Frame M n,
        (rows 0).phase = .initial ∧ (rows (Fin.last H)).phase = .terminal ∧
        (∀ t : Fin H, (rows t.castSucc).FullStep (rows t.succ)) ∧
        StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static) := by
  constructor
  · exact ClockedFrameConstruction.exists_trace_of_halts M input hinput
  · rintro ⟨n, H, hH, rows, h0, hlast, hstep, hvalid⟩
    apply trace_halts M input hH rows h0 hlast
    · intro t i
      simpa only [LocalSystem.rotate_symm_center, LocalSystem.rotate_center] using
        hstep t (LocalSystem.centerIndex i)
    · exact (rows 0).prefix_of_valid input hvalid

end TuranUniversality.Computation.ClockedLocalSystem
