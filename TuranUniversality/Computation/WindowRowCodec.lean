module

public import TuranUniversality.Computation.BoundedCellular
public import TuranUniversality.Computation.PositionTrack

@[expose] public section

/-! # Exact finite single-head rows and bounded tape configurations

A row with one actual machine head is parsed into a unique finite tape
window of the same width. The left buffer is read in the machine's
nearest-cell-first order. The parser does not assume an independently
supplied configuration. An accepted finite position track supplies its
unique head index.
-/

namespace TuranUniversality.Computation.WindowRowCodec

open Turing Cellular

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def SingleHead {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) : Prop :=
  ∀ i : Fin n, (r i).2 ≠ none ↔ i = j

/-- Decode all finite tape letters around the supplied actual head. -/
def ofRow {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) : WindowConfig Γ Λ where
  state := q
  left := List.ofFn fun k : Fin j.val => (r ⟨j.val - 1 - k.val, by omega⟩).1
  head := (r j).1
  right := List.ofFn fun k : Fin (n - j.val - 1) => (r ⟨j.val + 1 + k.val, by omega⟩).1

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem ofRow_left_length {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) :
    (ofRow r j q).left.length = j.val := by simp [ofRow]

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem ofRow_right_length {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) :
    (ofRow r j q).right.length = n - j.val - 1 := by simp [ofRow]

omit [Inhabited Γ] [Inhabited Λ] in
@[simp] theorem ofRow_width {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) :
    (ofRow r j q).width = n := by
  simp only [WindowConfig.width, ofRow_left_length, ofRow_right_length]
  omega

omit [Inhabited Λ] in
theorem windowRow_head (w : WindowConfig Γ Λ) :
    windowRow w (w.left.length : ℤ) = (w.head, some w.state) := by
  simp [windowRow, row, WindowConfig.toCfg]

omit [Inhabited Λ] in
theorem windowRow_left (w : WindowConfig Γ Λ) (k : ℕ) (hk : k < w.left.length) :
    (windowRow w ((w.left.length - 1 - k : ℕ) : ℤ)).1 = w.left[k] := by
  have heq : ((w.left.length - 1 - k : ℕ) : ℤ) - w.left.length = -((k + 1 : ℕ) : ℤ) := by omega
  change w.toCfg.Tape.nth _ = _
  rw [heq]
  change w.left.getI k = w.left[k]
  exact List.getI_eq_getElem _ hk

omit [Inhabited Λ] in
theorem windowRow_right (w : WindowConfig Γ Λ) (k : ℕ) (hk : k < w.right.length) :
    (windowRow w ((w.left.length + 1 + k : ℕ) : ℤ)).1 = w.right[k] := by
  have heq : ((w.left.length + 1 + k : ℕ) : ℤ) - w.left.length = ((k + 1 : ℕ) : ℤ) := by omega
  change w.toCfg.Tape.nth _ = _
  rw [heq]
  change w.right.getI k = w.right[k]
  exact List.getI_eq_getElem _ hk

omit [Inhabited Λ] in
theorem ofRow_letter {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) (i : Fin n) :
    (windowRow (ofRow r j q) (i : ℤ)).1 = (r i).1 := by
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · let k := j.val - 1 - i.val
    have hk : k < (ofRow r j q).left.length := by rw [ofRow_left_length]; omega
    have hindex : j.val - 1 - k = i.val := by omega
    have h := windowRow_left (ofRow r j q) k hk
    simpa only [ofRow, List.length_ofFn, List.getElem_ofFn, hindex] using h
  · have hji : i = j := Fin.ext hij
    subst i
    simpa [ofRow] using congrArg Prod.fst (windowRow_head (ofRow r j q))
  · let k := i.val - j.val - 1
    have hk : k < (ofRow r j q).right.length := by rw [ofRow_right_length]; omega
    have hindex : j.val + 1 + k = i.val := by omega
    have h := windowRow_right (ofRow r j q) k hk
    simpa only [ofRow, List.length_ofFn, List.getElem_ofFn, hindex] using h

omit [Inhabited Λ] in
theorem ofRow_head {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ) (i : Fin n) :
    (windowRow (ofRow r j q) (i : ℤ)).2 = if i = j then some q else none := by
  simp only [windowRow, row, ofRow, List.length_ofFn, WindowConfig.toCfg]
  congr 1
  simp [Fin.ext_iff]

omit [Inhabited Λ] in
theorem ofRow_spec {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (q : Λ)
    (hj : SingleHead r j) (hq : (r j).2 = some q) :
    restrict n (windowRow (ofRow r j q)) = r := by
  funext i
  apply Prod.ext
  · exact ofRow_letter r j q i
  · rw [show (restrict n (windowRow (ofRow r j q)) i).2 =
      (windowRow (ofRow r j q) (i : ℤ)).2 from rfl, ofRow_head]
    by_cases hi : i = j
    · simpa [hi] using hq.symm
    · rw [ite_eq_right hi]
      exact (not_not.mp (fun hh => hi ((hj i).mp hh))).symm

omit [Inhabited Λ] in
theorem exists_window {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (hj : SingleHead r j) :
    ∃ w : WindowConfig Γ Λ,
      w.width = n ∧ w.left.length = j.val ∧ restrict n (windowRow w) = r := by
  have hne : (r j).2 ≠ none := (hj j).mpr rfl
  cases hq : (r j).2 with
  | none => exact (hne hq).elim
  | some q =>
      exact ⟨ofRow r j q, ofRow_width r j q, ofRow_left_length r j q,
        ofRow_spec r j q hj hq⟩

omit [Inhabited Λ] in
theorem extend_eq_of_representation {n : ℕ} (r : FiniteRow n Γ Λ)
    (w : WindowConfig Γ Λ) (hw : w.width = n) (hr : restrict n (windowRow w) = r) :
    extend r = windowRow w := by
  rw [← hr]
  apply extend_restrict
  rw [← hw]
  exact windowRow_supported w

omit [Inhabited Λ] in
theorem representation_of_extend_eq {n : ℕ} (r : FiniteRow n Γ Λ)
    (w : WindowConfig Γ Λ) (hr : extend r = windowRow w) :
    restrict n (windowRow w) = r := by
  funext i
  change windowRow w (i : ℤ) = r i
  rw [← hr, extend_at]

omit [Inhabited Λ] in
/-- A finite width removes the otherwise irrelevant ambiguity of appending
extra blank cells beyond the two ends of an infinite tape row. -/
theorem windowRow_injective_of_width {w w' : WindowConfig Γ Λ}
    (hwidth : w.width = w'.width) (hrow : windowRow w = windowRow w') : w = w' := by
  have hh := congrArg Prod.snd (congrFun hrow (w.left.length : ℤ))
  have hpos : (w.left.length : ℤ) = w'.left.length := by
    by_contra hne
    simp [windowRow, row, hne] at hh
  have hl : w.left.length = w'.left.length := by exact_mod_cast hpos
  have hr : w.right.length = w'.right.length := by
    simp only [WindowConfig.width] at hwidth
    omega
  have hhead := congrFun hrow (w.left.length : ℤ)
  rw [windowRow_head, hpos, windowRow_head] at hhead
  have hletter : w.head = w'.head := congrArg Prod.fst hhead
  have hstate : w.state = w'.state := Option.some.inj (congrArg Prod.snd hhead)
  have hleft : w.left = w'.left := by
    apply List.ext_getElem hl
    intro k hk hk'
    calc
      w.left[k] = (windowRow w ((w.left.length - 1 - k : ℕ) : ℤ)).1 := (windowRow_left w k hk).symm
      _ = (windowRow w' ((w'.left.length - 1 - k : ℕ) : ℤ)).1 := by rw [hrow, hl]
      _ = w'.left[k] := windowRow_left w' k hk'
  have hright : w.right = w'.right := by
    apply List.ext_getElem hr
    intro k hk hk'
    calc
      w.right[k] = (windowRow w ((w.left.length + 1 + k : ℕ) : ℤ)).1 := (windowRow_right w k hk).symm
      _ = (windowRow w' ((w'.left.length + 1 + k : ℕ) : ℤ)).1 := by rw [hrow, hl]
      _ = w'.right[k] := windowRow_right w' k hk'
  cases w
  cases w'
  simp_all

omit [Inhabited Λ] in
theorem representation_unique {n : ℕ} (r : FiniteRow n Γ Λ)
    {w w' : WindowConfig Γ Λ} (hw : w.width = n) (hw' : w'.width = n)
    (hr : restrict n (windowRow w) = r) (hr' : restrict n (windowRow w') = r) : w = w' :=
  windowRow_injective_of_width (hw.trans hw'.symm)
    ((extend_eq_of_representation r w hw hr).symm.trans (extend_eq_of_representation r w' hw' hr'))

omit [Inhabited Λ] in
theorem exists_unique_window {n : ℕ} (r : FiniteRow n Γ Λ) (j : Fin n) (hj : SingleHead r j) :
    ∃! w : WindowConfig Γ Λ, w.width = n ∧ restrict n (windowRow w) = r := by
  obtain ⟨w, hw, _, hr⟩ := exists_window r j hj
  exact ⟨w, ⟨hw, hr⟩, fun w' hw' => representation_unique r hw'.1 hw hw'.2 hr⟩

omit [Inhabited Γ] [Inhabited Λ] in
theorem singleHead_of_track {n : ℕ} (r : FiniteRow n Γ Λ) (track : Fin n → PositionTrack.Mark)
    (haccepted : PositionTrack.Accepted (List.ofFn track))
    (hmatch : ∀ i, track i = .head ↔ (r i).2 ≠ none) :
    ∃ j : Fin n, track = PositionTrack.mark j ∧ SingleHead r j := by
  obtain ⟨j, hj⟩ := (PositionTrack.accepted_ofFn_iff track).mp haccepted
  refine ⟨j, hj, fun i => ?_⟩
  rw [← hmatch i, hj, PositionTrack.mark_head_iff]

omit [Inhabited Λ] in
/-- Actual finite position grammar supplies a unique tape window. -/
theorem exists_unique_window_of_track {n : ℕ} (r : FiniteRow n Γ Λ)
    (track : Fin n → PositionTrack.Mark)
    (haccepted : PositionTrack.Accepted (List.ofFn track))
    (hmatch : ∀ i, track i = .head ↔ (r i).2 ≠ none) :
    ∃! w : WindowConfig Γ Λ, w.width = n ∧ restrict n (windowRow w) = r := by
  obtain ⟨j, _, hj⟩ := singleHead_of_track r track haccepted hmatch
  exact exists_unique_window r j hj

/-- A target head excludes boundary overflow. Consequently a finite local
update between single-head rows is an actual bounded-machine step whenever
the source instruction is defined. -/
theorem step_of_finiteUpdate {n : ℕ} (M : TM0.Machine Γ Λ)
    (r r' : FiniteRow n Γ Λ) (w : WindowConfig Γ Λ)
    (hw : w.width = n) (hrow : restrict n (windowRow w) = r)
    (hstep : finiteUpdate M r = r') (hr' : ∃ j : Fin n, (r' j).2 ≠ none)
    (hactive : ¬WindowConfig.Terminal M w) :
    ∃ w' : WindowConfig Γ Λ, WindowConfig.step M w = some w' ∧
      w'.width = n ∧ restrict n (windowRow w') = r' := by
  have hext := extend_eq_of_representation r w hw hrow
  have hnext : extend r' = boundedUpdate n M (windowRow w) := by
    rw [← hstep, extend_finiteUpdate, hext]
  cases hs : WindowConfig.step M w with
  | some w' =>
      have hw' := (WindowConfig.width_step M hs).trans hw
      refine ⟨w', rfl, hw', representation_of_extend_eq r' w' ?_⟩
      rw [hnext, ← hw, boundedUpdate_window_step M hs]
  | none =>
      have hnone := boundedUpdate_overflow_headless M w hs hactive
      obtain ⟨j, hj⟩ := hr'
      apply False.elim
      apply hj
      have h := hnone (j : ℤ)
      rw [hw, ← hnext, extend_at] at h
      exact h

/-- For two decoded rows the successor configuration is determined exactly. -/
theorem step_eq_of_representations {n : ℕ} (M : TM0.Machine Γ Λ)
    (r r' : FiniteRow n Γ Λ) (w w' : WindowConfig Γ Λ)
    (hw : w.width = n) (hw' : w'.width = n)
    (hrow : restrict n (windowRow w) = r) (hrow' : restrict n (windowRow w') = r')
    (hstep : finiteUpdate M r = r') (hactive : ¬WindowConfig.Terminal M w) :
    WindowConfig.step M w = some w' := by
  have hhead : ∃ j : Fin n, (r' j).2 ≠ none := by
    let j : Fin n := ⟨w'.left.length, by simp only [WindowConfig.width] at hw'; omega⟩
    refine ⟨j, ?_⟩
    rw [← hrow']
    change (windowRow w' (w'.left.length : ℤ)).2 ≠ none
    rw [windowRow_head]
    simp
  obtain ⟨v, hs, hv, hvr⟩ := step_of_finiteUpdate M r r' w hw hrow hstep hhead hactive
  rw [representation_unique r' hv hw' hvr hrow'] at hs
  exact hs

end TuranUniversality.Computation.WindowRowCodec
