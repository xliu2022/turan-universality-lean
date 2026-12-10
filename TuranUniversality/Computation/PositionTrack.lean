module

public import TuranUniversality.Computation.ResetGrammar

/-!
# Finite local position tracks for work and outward clock heads

The three actual cell states `pre/head/post` enforce exactly one head between
walls, and none on a periodic wall-free row.  Moving a head left or right is
a deterministic radius-one operation.  The position numbers in row-level
clock semantics are therefore readable from genuine finite local tracks.
-/

@[expose] public section

namespace TuranUniversality.Computation.PositionTrack

inductive Mark where
  | pre | head | post
  deriving DecidableEq, Repr

instance markFintype : Fintype Mark where
  elems := {.pre, .head, .post}
  complete m := by cases m <;> simp

open Mark

def Adjacent : Mark → Mark → Prop
  | pre, pre | pre, head | head, post | post, post => True
  | _, _ => False

def Starts : Mark → Prop
  | pre | head => True
  | post => False

def Ends : Mark → Prop
  | head | post => True
  | pre => False

def Tail : Mark → List Mark → Prop
  | p, [] => Ends p
  | p, q :: s => Adjacent p q ∧ Tail q s

def Accepted : List Mark → Prop
  | [] => False
  | p :: s => Starts p ∧ Tail p s

theorem tail_post (s : List Mark) : Tail post s ↔ s = List.replicate s.length post := by
  induction s with
  | nil => simp [Tail, Ends]
  | cons q s ih => cases q <;> simp [Tail, Adjacent, ih, List.replicate_succ]

theorem tail_head (s : List Mark) : Tail head s ↔ s = List.replicate s.length post := by
  cases s with
  | nil => simp [Tail, Ends]
  | cons q s => cases q <;> simp [Tail, Adjacent, tail_post, List.replicate_succ]

theorem tail_pre_form {s : List Mark} (h : Tail pre s) :
    ∃ a b, s = List.replicate a pre ++ head :: List.replicate b post := by
  induction s with
  | nil => exact h.elim
  | cons q s ih =>
    cases q with
    | pre =>
      obtain ⟨a, b, hs⟩ := ih h.2
      exact ⟨a + 1, b, by simp [List.replicate_succ, hs]⟩
    | head =>
      exact ⟨0, s.length, by simpa using congrArg (List.cons head) ((tail_head s).mp h.2)⟩
    | post => exact h.1.elim

theorem tail_pre_word (a b : ℕ) : Tail pre (List.replicate a pre ++ head :: List.replicate b post) := by
  induction a with
  | zero => simp [Tail, Adjacent, tail_head]
  | succ a ih => simpa [List.replicate_succ, Tail, Adjacent] using ih

theorem accepted_word (a b : ℕ) : Accepted (List.replicate a pre ++ head :: List.replicate b post) := by
  cases a with
  | zero => simp [Accepted, Starts, tail_head]
  | succ a => simpa [List.replicate_succ, Accepted, Starts] using tail_pre_word a b

theorem accepted_iff (s : List Mark) :
    Accepted s ↔ ∃ a b, s = List.replicate a pre ++ head :: List.replicate b post := by
  constructor
  · intro h
    cases s with
    | nil => exact h.elim
    | cons q s =>
      cases q with
      | pre =>
        obtain ⟨a, b, hs⟩ := tail_pre_form h.2
        exact ⟨a + 1, b, by simp [List.replicate_succ, hs]⟩
      | head =>
        exact ⟨0, s.length, by simpa using congrArg (List.cons head) ((tail_head s).mp h.2)⟩
      | post => exact h.1.elim
  · rintro ⟨a, b, rfl⟩
    exact accepted_word a b

def mark {n : ℕ} (j i : Fin n) : Mark :=
  if i.val < j.val then pre else if i.val = j.val then head else post

def fromTag : ResetGrammar.Tag → Mark
  | .pre => pre
  | .halt => head
  | .post => post
  | _ => pre

theorem fromTag_resetTag {n : ℕ} (j i : Fin n) :
    fromTag (ResetGrammar.resetTag j i) = mark j i := by
  simp only [ResetGrammar.resetTag, mark]
  split_ifs <;> rfl

theorem mark_word {n : ℕ} (j : Fin n) :
    List.ofFn (mark j) = List.replicate j.val pre ++ head :: List.replicate (n - (j.val + 1)) post := by
  have h := congrArg (List.map fromTag) (ResetGrammar.resetTag_word j)
  have he : fromTag ∘ ResetGrammar.resetTag j = mark j := funext (fromTag_resetTag j)
  rw [List.map_ofFn, he] at h
  simpa only [List.map_append, List.map_replicate, List.map_cons, fromTag, Nat.sub_sub] using h

theorem mark_accepted {n : ℕ} (j : Fin n) : Accepted (List.ofFn (mark j)) := by
  rw [mark_word]
  exact accepted_word _ _

@[simp] theorem mark_head_iff {n : ℕ} (j i : Fin n) : mark j i = head ↔ i = j := by
  by_cases h : i.val < j.val
  · simp [mark, h, Fin.ext_iff, show i.val ≠ j.val by omega]
  · simp [mark, h, Fin.ext_iff]

/-- Every locally accepted wall segment has one actual position, with all
other records fixed by whether they lie before or after it. -/
theorem accepted_ofFn_iff {n : ℕ} (row : Fin n → Mark) :
    Accepted (List.ofFn row) ↔ ∃ j : Fin n, row = mark j := by
  constructor
  · intro h
    obtain ⟨a, b, hs⟩ := (accepted_iff _).mp h
    have hlen := congrArg List.length hs
    simp only [List.length_ofFn, List.length_append, List.length_replicate, List.length_cons] at hlen
    let j : Fin n := ⟨a, by omega⟩
    refine ⟨j, ?_⟩
    apply List.ofFn_inj.mp
    rw [hs, mark_word]
    have hj : j.val = a := rfl
    rw [hj, show n - (a + 1) = b by omega]
  · rintro ⟨j, rfl⟩
    exact mark_accepted j

theorem mark_injective {n : ℕ} : Function.Injective (mark (n := n)) := by
  intro j k h
  have hj := congrFun h j
  have heq : mark k j = head := hj.symm.trans ((mark_head_iff j j).mpr rfl)
  exact (mark_head_iff k j).mp heq

def rank : Mark → ℕ
  | pre => 0 | head => 1 | post => 2

theorem adjacent_rank {a b : Mark} (h : Adjacent a b) : rank a ≤ rank b := by
  cases a <;> cases b <;> simp_all [Adjacent, rank]

theorem head_next {m : Mark} (h : Adjacent head m) : m = post := by
  cases m <;> simp_all [Adjacent]

/-- A wall-free cyclic track cannot contain a head: the strict increase
after a head is incompatible with returning to the same finite position. -/
theorem periodic_no_head (row : ℕ → Mark) (W : ℕ) (hW : 0 < W)
    (hperiod : ∀ i, row (i + W) = row i) (hpair : ∀ i, Adjacent (row i) (row (i + 1))) :
    ∀ i, row i ≠ head := by
  have hmono : ∀ i d, rank (row i) ≤ rank (row (i + d)) := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (adjacent_rank (hpair (i + d)))
  intro i hi
  have hnext : row (i + 1) = post := head_next (hi ▸ hpair i)
  have hh := hmono (i + 1) (W - 1)
  rw [show (i + 1) + (W - 1) = i + W by omega, hperiod, hnext, hi] at hh
  exact Nat.not_succ_le_self 1 hh

/-- Radius-one right shift.  Off-grammar records are still assigned a single
deterministic output. -/
def rightLocal (left center : Mark) : Mark :=
  if left = head then head else if center = head then pre else center

def leftLocal (center right : Mark) : Mark :=
  if right = head then head else if center = head then post else center

def rightUpdate {n : ℕ} (row : Fin n → Mark) (i : Fin n) : Mark :=
  rightLocal (if hi : i.val = 0 then pre else row ⟨i.val - 1, by omega⟩) (row i)

def leftUpdate {n : ℕ} (row : Fin n → Mark) (i : Fin n) : Mark :=
  leftLocal (row i) (if hi : i.val + 1 < n then row ⟨i.val + 1, hi⟩ else post)

theorem rightUpdate_mark {n : ℕ} (j k : Fin n) (hk : k.val = j.val + 1) :
    rightUpdate (mark j) = mark k := by
  funext i
  simp only [rightUpdate, rightLocal, mark]
  split_ifs <;> simp_all <;> omega

theorem leftUpdate_mark {n : ℕ} (j k : Fin n) (hk : j.val = k.val + 1) :
    leftUpdate (mark j) = mark k := by
  funext i
  simp only [leftUpdate, leftLocal, mark]
  split_ifs <;> simp_all <;> omega

end TuranUniversality.Computation.PositionTrack
