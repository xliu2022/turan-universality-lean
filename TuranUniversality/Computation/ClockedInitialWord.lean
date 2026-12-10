module

public import TuranUniversality.Computation.ClockedInitialConstruction

/-! # The prescribed finite static word and all three initialization positions -/

@[expose] public section

namespace TuranUniversality.Computation.ClockedFrameConstruction

open Turing Cellular ResetProtocol ClockedLocalSystem

set_option backward.isDefEq.respectTransparency false

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def staticWord (k c : ℕ) (a : Γ) (v : List Γ) : List (StaticInput.Symbol Γ) :=
  List.replicate k .before ++ .start a :: v.map .input ++ .finish :: List.replicate c .after

def staticWidth (k c : ℕ) (v : List Γ) : ℕ := k + v.length + c + 2

omit [Inhabited Γ] [Inhabited Λ] in
theorem staticWord_length (k c : ℕ) (a : Γ) (v : List Γ) :
    (staticWord k c a v).length = staticWidth k c v := by
  simp [staticWord, staticWidth]
  omega

def staticRow (k c : ℕ) (a : Γ) (v : List Γ) : Fin (staticWidth k c v) → StaticInput.Symbol Γ :=
  fun i => (staticWord k c a v)[i.val]'(by rw [staticWord_length]; exact i.isLt)

omit [Inhabited Γ] [Inhabited Λ] in
theorem staticRow_word (k c : ℕ) (a : Γ) (v : List Γ) :
    List.ofFn (staticRow k c a v) = staticWord k c a v := by
  apply List.ext_getElem
  · rw [List.length_ofFn, staticWord_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, staticRow]

omit [Inhabited Γ] [Inhabited Λ] in
theorem staticRow_valid (k c : ℕ) (a : Γ) (v : List Γ) :
    StaticInput.Valid (a :: v) (List.ofFn (staticRow k c a v)) := by
  rw [staticRow_word]
  exact (StaticInput.valid_iff _ _).mpr ⟨k, c, List.cons_ne_nil _ _, rfl⟩

def startPosition (k c : ℕ) (v : List Γ) : Fin (staticWidth k c v) :=
  ⟨k, by simp only [staticWidth]; omega⟩

def finishPosition (k c : ℕ) (v : List Γ) : Fin (staticWidth k c v) :=
  ⟨k + v.length + 1, by simp only [staticWidth]; omega⟩

def leftInitialPosition (k c : ℕ) (v : List Γ) : Fin (staticWidth (k + 1) c v) :=
  ⟨k, by simp only [staticWidth]; omega⟩

omit [Inhabited Γ] [Inhabited Λ] in
theorem staticRow_work (k c : ℕ) (a : Γ) (v : List Γ) :
    (fun i => staticWork (staticRow k c a v i)) = PositionTrack.mark (startPosition k c v) := by
  apply List.ofFn_injective
  change List.ofFn (staticWork ∘ staticRow k c a v) = _
  rw [← List.map_ofFn, staticRow_word, PositionTrack.mark_word]
  have hlen : staticWidth k c v - ((startPosition k c v).val + 1) = v.length + (c + 1) := by
    simp only [staticWidth, startPosition]
    omega
  rw [hlen]
  simp [staticWord, staticWork, startPosition, List.map_map, Function.comp_def,
    List.replicate_add, List.replicate_succ]

omit [Inhabited Γ] [Inhabited Λ] in
theorem staticRow_right (k c : ℕ) (a : Γ) (v : List Γ) :
    (fun i => staticRightClock (staticRow k c a v i)) =
      PositionTrack.mark (finishPosition k c v) := by
  apply List.ofFn_injective
  change List.ofFn (staticRightClock ∘ staticRow k c a v) = _
  rw [← List.map_ofFn, staticRow_word, PositionTrack.mark_word]
  have hlen : staticWidth k c v - ((finishPosition k c v).val + 1) = c := by
    simp only [staticWidth, finishPosition]
    omega
  rw [hlen]
  simp [staticWord, staticRightClock, finishPosition, List.map_map, Function.comp_def,
    List.replicate_add, List.replicate_succ, List.append_assoc, -List.replicate_append_replicate]
  clear hlen
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [List.replicate_succ, List.cons_append] using
        (congrArg (List.cons PositionTrack.Mark.pre) ih)

theorem staticRow_frozen (k c : ℕ) (a : Γ) (v : List Γ) :
    (fun i => StaticInput.frozen (Λ := Λ) (staticRow k c a v i)) =
      (windowData (StaticInput.paddedWindow k (c + 1) a v) :
        FiniteRow (staticWidth k c v) Γ Λ) := by
  have hmap : (staticWord k c a v).map (StaticInput.frozen (Λ := Λ)) =
      StaticInput.frozenCells k (c + 1) a v := by
    simp [staticWord, StaticInput.frozenCells, StaticInput.frozen,
      List.map_map, Function.comp_def, List.replicate_succ, blankCell]
  funext i
  have hi : i.val < (staticWord k c a v).length := by rw [staticWord_length]; exact i.isLt
  change StaticInput.frozen ((staticWord k c a v)[i.val]'hi) =
    windowRow (StaticInput.paddedWindow k (c + 1) a v) (i : ℤ)
  rw [StaticInput.paddedWindow_at]
  rw [← hmap, List.getI_eq_getElem _ (by simpa only [List.length_map] using hi),
    List.getElem_map]

theorem staticWindow_width (k c : ℕ) (a : Γ) (v : List Γ) :
    (StaticInput.paddedWindow (Λ := Λ) k (c + 1) a v).width = staticWidth k c v := by
  simp [StaticInput.paddedWindow, WindowConfig.width, staticWidth]
  omega

def canonicalInitialFrame (M : TM0.Machine Γ Λ) (k c : ℕ) (a : Γ) (v : List Γ) :
    Frame M (staticWidth (k + 1) c v) :=
  initialFrame M (staticRow (k + 1) c a v) (staticRow_valid (k + 1) c a v).1
    (startPosition (k + 1) c v) (leftInitialPosition k c v) (finishPosition (k + 1) c v)
    rfl (congrFun (staticRow_work (k + 1) c a v))
    (congrFun (staticRow_right (k + 1) c a v))

theorem canonicalInitial_static (M : TM0.Machine Γ Λ) (k c : ℕ) (a : Γ) (v : List Γ) :
    (canonicalInitialFrame M k c a v).projectFrame.toFrame.static = staticRow (k + 1) c a v := by
  funext i
  change LocalSystem.staticOf (LocalSystem.framedLabel (staticRow (k + 1) c a v)
    (initialRow (Λ := Λ) (staticWidth (k + 1) c v)) (LocalSystem.centerIndex i)) = _
  rw [LocalSystem.framedLabel_center]
  rfl

theorem canonicalInitial_valid (M : TM0.Machine Γ Λ) (k c : ℕ) (a : Γ) (v : List Γ) :
    StaticInput.Valid (a :: v)
      (List.ofFn (canonicalInitialFrame M k c a v).projectFrame.toFrame.static) := by
  rw [canonicalInitial_static]
  exact staticRow_valid (k + 1) c a v

theorem canonicalInitial_fullStep (M : TM0.Machine Γ Λ) (k c : ℕ) (a : Γ) (v : List Γ) :
    (canonicalInitialFrame M k c a v).FullStep
      (runningFrame M (staticRow (k + 1) c a v) (staticRow_valid (k + 1) c a v).1
        (StaticInput.paddedWindow (k + 1) (c + 1) a v) (staticWindow_width (k + 1) c a v)
        (leftInitialPosition k c v) (finishPosition (k + 1) c v)) := by
  apply initial_fullStep
  · apply Fin.ext
    simp [startPosition, WindowWorkMark.position, StaticInput.paddedWindow]
  · exact staticRow_frozen (k + 1) c a v

end TuranUniversality.Computation.ClockedFrameConstruction
