module

public import TuranUniversality.StructuralThree.CommutingHorizontalRows

@[expose] public section

/-! # Finite cylinders from local row transport and an actual time path

Horizontal rows are already obtained from actual finite matchings. The
construction here takes their distinguished time path and the local
commutation and stage rules, and proves that all rows have one common
width and every corresponding position is joined by an actual time edge.
The no-time-return property additionally makes different rows disjoint.
This is geometry only: no machine transition table or halting equivalence
is asserted by the cylinder structure.
-/

namespace TuranUniversality.StructuralThree.FiniteCausalCylinder

open Weighted FiniteHorizontalCycles CommutingHorizontalRows

universe u
variable {Data : Type u} [DecidableEq Data] {U A B : Finset Data}

/-- Horizontal directions are both allowed, but time is forward only. -/
def Step (H : PartialMatching U U) (V : PartialMatching A B) (a b : Data) : Prop :=
  (a, b) ∈ H.pairs ∨ (b, a) ∈ H.pairs ∨ (a, b) ∈ V.pairs

def Reachable (H : PartialMatching U U) (V : PartialMatching A B) (a b : Data) : Prop :=
  Relation.ReflTransGen (Step H V) a b

/-- The local absence of a reachable directed return around a time edge.
The effective-energy forward gate supplies this property. -/
def NoTimeReturn (H : PartialMatching U U) (V : PartialMatching A B)
    (Reach : Data → Prop) : Prop :=
  ∀ a b, Reach a → (a, b) ∈ V.pairs → ¬ Reachable H V b a

omit [DecidableEq Data] in
theorem horizontal_symm {H : PartialMatching U U} {a b : Data}
    (h : Relation.ReflTransGen (fun c d => (c, d) ∈ H.pairs ∨ (d, c) ∈ H.pairs) a b) :
    Relation.ReflTransGen (fun c d => (c, d) ∈ H.pairs ∨ (d, c) ∈ H.pairs) b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact Relation.ReflTransGen.head
      (r := fun c d => (c, d) ∈ H.pairs ∨ (d, c) ∈ H.pairs) h.symm ih

omit [DecidableEq Data] in
theorem horizontal_reachable {H : PartialMatching U U} {V : PartialMatching A B}
    {a b : Data}
    (h : Relation.ReflTransGen (fun c d => (c, d) ∈ H.pairs ∨ (d, c) ∈ H.pairs) a b) :
    Reachable H V a b := by
  apply Relation.ReflTransGen.mono (fun _ _ h => ?_) a b h
  exact h.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem row_reachable {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a z : Data} (C : Cycle H Reach a) (hz : z ∈ C.vertices) :
    Reachable H V a z ∧ Reachable H V z a := by
  have h := (C.component_iff z).mpr hz
  exact ⟨horizontal_reachable h, horizontal_reachable (horizontal_symm h)⟩

omit [DecidableEq Data] in
/-- A finite adjacent chain connects every earlier index to every later
index. This lemma does not assume the path is already transitively closed. -/
theorem fin_chain_reachable {R : Data → Data → Prop} {n : ℕ}
    (p : Fin (n + 1) → Data)
    (hp : ∀ i : Fin n, R (p i.castSucc) (p i.succ))
    (i j : Fin (n + 1)) (hij : i ≤ j) : Relation.ReflTransGen R (p i) (p j) := by
  induction j using Fin.induction generalizing i with
  | zero =>
    have hi : i = 0 := by
      apply Fin.ext
      have h : i.val ≤ 0 := hij
      exact Nat.eq_zero_of_le_zero h
    subst i
    exact .refl
  | succ j ih =>
    by_cases hle : i ≤ j.castSucc
    · exact (ih i hle).tail (hp j)
    · have hi : i = j.succ := by
        apply Fin.ext
        change i.val = j.val + 1
        have hij' : i.val ≤ j.val + 1 := hij
        have hgt : j.val < i.val := Nat.lt_of_not_ge hle
        omega
      subst i
      exact .refl

/-- A finite array of complete H rows linked at every position by V. -/
structure Cylinder (H : PartialMatching U U) (V : PartialMatching A B)
    (Reach : Data → Prop) (start finish : Data) where
  height : ℕ
  width : ℕ
  width_pos : 0 < width
  spine : Fin (height + 1) → Data
  first : spine 0 = start
  last : spine (Fin.last height) = finish
  row : ∀ t, Cycle H Reach (spine t)
  width_eq : ∀ t, (row t).length = width
  vertical : ∀ t : Fin height, ∀ i,
    ((row t.castSucc).vertex i, (row t.succ).vertex i) ∈ V.pairs

/-- Assemble a distinguished actual time path into equal-width rows.
The needed V incidences are obtained from nonterminal row synchronization;
commutation then forces all horizontal positions to be transported. -/
noncomputable def of_rows {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} (terminal : Data → Bool)
    (hcomm : Commutes H V) (hsync : Preserves H terminal)
    (hout : ∀ a ∈ U, Reach a → terminal a = false → ∃ b, (a, b) ∈ V.pairs)
    (hsource : ∀ a b, (a, b) ∈ V.pairs → terminal a = false)
    {n : ℕ} (p : Fin (n + 1) → Data) (row : ∀ t, Cycle H Reach (p t))
    (hp : ∀ t : Fin n, (p t.castSucc, p t.succ) ∈ V.pairs) :
    Cylinder H V Reach (p 0) (p (Fin.last n)) := by
  have htransfer (t : Fin n) :
      (row t.castSucc).length = (row t.succ).length ∧
        ∀ i, ((row t.castSucc).vertex i, (row t.succ).vertex i) ∈ V.pairs :=
    transport_of_nonterminal (row t.castSucc) (row t.succ) terminal
      hcomm hsync hout (hsource _ _ (hp t)) (hp t)
  refine
    { height := n
      width := (row 0).length
      width_pos := (row 0).positive
      spine := p
      first := rfl
      last := rfl
      row := row
      width_eq := ?_
      vertical := fun t => (htransfer t).2 }
  intro t
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih => exact (htransfer t).1.symm.trans ih

omit [DecidableEq Data] in
theorem Cylinder.spine_vertical {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b) (t : Fin C.height) :
    (C.spine t.castSucc, C.spine t.succ) ∈ V.pairs := by
  simpa only [(C.row t.castSucc).start_eq, (C.row t.succ).start_eq] using C.vertical t 0

omit [DecidableEq Data] in
theorem Cylinder.spine_reachable {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (i j : Fin (C.height + 1)) (hij : i ≤ j) : Reachable H V (C.spine i) (C.spine j) :=
  fin_chain_reachable C.spine (fun t => Or.inr (Or.inr (C.spine_vertical t))) i j hij

omit [DecidableEq Data] in
/-- Any horizontal label, in particular the initial or terminal flag,
is constant across each constructed row. -/
theorem Cylinder.row_label {Label : Type*} {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cylinder H V Reach a b) (label : Data → Label) (hlabel : Preserves H label)
    (t : Fin (C.height + 1)) (i : ℕ) : label ((C.row t).vertex i) = label (C.spine t) :=
  label_constant (C.row t) label hlabel i

omit [DecidableEq Data] in
theorem Cylinder.first_row_label {Label : Type*} {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cylinder H V Reach a b) (label : Data → Label) (hlabel : Preserves H label)
    (i : ℕ) : label ((C.row 0).vertex i) = label a := by
  rw [C.row_label label hlabel, C.first]

omit [DecidableEq Data] in
theorem Cylinder.last_row_label {Label : Type*} {H : PartialMatching U U}
    {V : PartialMatching A B} {Reach : Data → Prop} {a b : Data}
    (C : Cylinder H V Reach a b) (label : Data → Label) (hlabel : Preserves H label)
    (i : ℕ) : label ((C.row (Fin.last C.height)).vertex i) = label b := by
  rw [C.row_label label hlabel, C.last]

/-- If a later row met an earlier one, the intervening time path and
horizontal paths inside both rows would return around the first time
edge. The forward-gate exclusion therefore makes the rows disjoint. -/
theorem Cylinder.rows_disjoint_of_lt {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (hno : NoTimeReturn H V Reach) (i j : Fin (C.height + 1)) (hij : i < j) :
    Disjoint (C.row i).vertices (C.row j).vertices := by
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  have hi : i.val < C.height := by have := j.isLt; change i.val < j.val at hij; omega
  let t : Fin C.height := ⟨i.val, hi⟩
  have ht : t.castSucc = i := rfl
  have hnext : t.succ ≤ j := by
    change i.val + 1 ≤ j.val
    exact hij
  have hreach : Reach (C.spine t.castSucc) := by
    simpa only [(C.row t.castSucc).start_eq] using (C.row t.castSucc).reachable 0
  apply hno _ _ hreach (C.spine_vertical t)
  have hchain := C.spine_reachable t.succ j hnext
  have hjz : Reachable H V (C.spine j) z := (row_reachable (C.row j) hzj).1
  have hzi' : Reachable H V z (C.spine t.castSucc) := by
    simpa only [ht] using (row_reachable (C.row i) hzi).2
  exact hchain.trans (hjz.trans hzi')

theorem Cylinder.rows_disjoint {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (hno : NoTimeReturn H V Reach) (i j : Fin (C.height + 1)) (hij : i ≠ j) :
    Disjoint (C.row i).vertices (C.row j).vertices := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact C.rows_disjoint_of_lt hno i j h
  · exact (C.rows_disjoint_of_lt hno j i h).symm

/-- Numbered cells in the finite cylinder, with exactly one period of
each row. -/
def Cylinder.cell {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (p : Fin (C.height + 1) × Fin C.width) : Data :=
  (C.row p.1).vertex p.2

theorem Cylinder.cell_mem_row {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (p : Fin (C.height + 1) × Fin C.width) : C.cell p ∈ (C.row p.1).vertices := by
  apply Finset.mem_image.mpr
  exact ⟨p.2, Finset.mem_range.mpr (by rw [C.width_eq]; exact p.2.isLt), rfl⟩

omit [DecidableEq Data] in
theorem Cylinder.cell_mem {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (p : Fin (C.height + 1) × Fin C.width) : C.cell p ∈ U :=
  (C.row p.1).mem p.2

/-- There are no identifications between times or between positions
inside one period. Thus the cylinder is an actual embedded finite array. -/
theorem Cylinder.cell_injective {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (hno : NoTimeReturn H V Reach) : Function.Injective C.cell := by
  rintro ⟨t, i⟩ ⟨s, j⟩ heq
  have hts : t = s := by
    by_contra hts
    have hdis := Finset.disjoint_left.mp (C.rows_disjoint hno t s hts)
    exact hdis (C.cell_mem_row (t, i)) (heq ▸ C.cell_mem_row (s, j))
  subst s
  have hij : i = j := by
    apply Fin.ext
    exact (C.row t).distinct
      (by rw [C.width_eq]; exact i.isLt) (by rw [C.width_eq]; exact j.isLt) heq
  subst j
  rfl

/-- The full row array fits in the actual finite master domain. -/
theorem Cylinder.size_le {H : PartialMatching U U} {V : PartialMatching A B}
    {Reach : Data → Prop} {a b : Data} (C : Cylinder H V Reach a b)
    (hno : NoTimeReturn H V Reach) : (C.height + 1) * C.width ≤ U.card := by
  let f : Fin (C.height + 1) × Fin C.width → U := fun p => ⟨C.cell p, C.cell_mem p⟩
  have hf : Function.Injective f := by
    intro p q hpq
    exact C.cell_injective hno (congrArg Subtype.val hpq)
  simpa using Fintype.card_le_of_injective f hf

section Network

open EffectiveEnergy
variable {Edge : Type*} [DecidableEq Edge]

/-- The cylinder relation is a subrelation of the actual effective
network whenever its H and V arrows have the specified physical edges. -/
theorem reachable_in_network {H : PartialMatching U U} {V : PartialMatching A B}
    (N : Network Data Edge)
    (hH : ∀ a b, (a, b) ∈ H.pairs → N.Step a b ∧ N.Step b a)
    (hV : ∀ a b, (a, b) ∈ V.pairs → N.Step a b)
    {a b : Data} (h : Reachable H V a b) : N.Reachable a b := by
  apply Relation.ReflTransGen.mono (fun a b hab => ?_) a b h
  rcases hab with hab | hab | hab
  · exact (hH a b hab).1
  · exact (hH b a hab).2
  · exact hV a b hab

/-- The actual forward gate discharges the no-time-return condition;
the local edge identifier is retained so that parallel named edges cause
no ambiguity. -/
theorem noTimeReturn_of_small_energy [Fintype Data]
    {H : PartialMatching U U} {V : PartialMatching A B}
    (N : Network Data Edge)
    (hH : ∀ a b, (a, b) ∈ H.pairs → N.Step a b ∧ N.Step b a)
    (hV : ∀ a b, (a, b) ∈ V.pairs →
      ∃ e ∈ N.edges, N.source e = a ∧ N.target e = b ∧ N.doubling e = true)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (root : Data) (v : ℝ)
    (ha : 0 < x root) (hv : 0 < v)
    (hmass : ∑ a, x a ≤ v) (henergy : N.energy x < (x root)^3 / (8*v)) :
    NoTimeReturn H V (N.Reachable root) := by
  intro a b hreach hab hreturn
  obtain ⟨e, he, hsource, htarget, hd⟩ := hV a b hab
  have hvstep : ∀ a b, (a, b) ∈ V.pairs → N.Step a b := by
    intro c d hcd
    obtain ⟨f, hf, hfs, hft, _⟩ := hV c d hcd
    simpa only [hfs, hft] using N.forward_step hf
  apply N.no_reachable_doubling_cycle x hx root v ha hv hmass henergy he hd
    (by simpa only [hsource] using hreach)
  simpa only [hsource, htarget] using reachable_in_network N hH hvstep hreturn

end Network

end TuranUniversality.StructuralThree.FiniteCausalCylinder
