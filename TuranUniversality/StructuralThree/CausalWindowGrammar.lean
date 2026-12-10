module

public import TuranUniversality.StructuralThree.CausalCommutationSemantics

@[expose] public section

/-! # Finite positive tables on arbitrary present H/V windows

A finite window specifies its master positions and its horizontal and
vertical arrows. Each arrow gets its own physical witnesses. Port positions
may coincide when the actual graph permits this; compatible identifications
are enumerated. The supplied finite table restricts the master labels only.
No conclusion about the correctness of the supplied machine is encoded here.
-/

namespace TuranUniversality.StructuralThree.CausalWindowGrammar

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedPositiveCertificates ComputationalGrammar
  CausalCommutationGrammar

universe u v
variable {Kind : Type u} {Block : Type v}
  [DecidableEq Kind] [DecidableEq Block] [Fintype Kind]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators

/-- A finite directed diagram of effective arrows. Repeated arrows and
overlapping endpoints are allowed and remain semantically meaningful. -/
structure Window (n h v : ℕ) where
  hSource : Fin h → Fin n
  hTarget : Fin h → Fin n
  vSource : Fin v → Fin n
  vTarget : Fin v → Fin n

def count (n h v : ℕ) : ℕ := n + (h + (v + v))

def cell {n h v : ℕ} (i : Fin n) : Fin (count n h v) := Fin.castAdd _ i
def hPort {n h v : ℕ} (i : Fin h) : Fin (count n h v) :=
  Fin.natAdd n (Fin.castAdd _ i)
def vHPort {n h v : ℕ} (i : Fin v) : Fin (count n h v) :=
  Fin.natAdd n (Fin.natAdd h (Fin.castAdd v i))
def vBPort {n h v : ℕ} (i : Fin v) : Fin (count n h v) :=
  Fin.natAdd n (Fin.natAdd h (Fin.natAdd v i))

/-- The finite slot assignment, computable without choosing an enumeration. -/
def assignment {Value : Type*} {n h v : ℕ} (c : Fin n → Value)
    (hp : Fin h → Value) (vh vb : Fin v → Value) : Fin (count n h v) → Value :=
  Fin.addCases c (Fin.addCases hp (Fin.addCases vh vb))

@[simp] theorem assignment_cell {Value : Type*} {n h v : ℕ} (c : Fin n → Value)
    (hp : Fin h → Value) (vh vb : Fin v → Value) (i : Fin n) :
    assignment c hp vh vb (cell i) = c i := by simp only [assignment, cell, Fin.addCases_left]

@[simp] theorem assignment_hPort {Value : Type*} {n h v : ℕ} (c : Fin n → Value)
    (hp : Fin h → Value) (vh vb : Fin v → Value) (i : Fin h) :
    assignment c hp vh vb (hPort i) = hp i := by
  simp only [assignment, hPort, Fin.addCases_left, Fin.addCases_right]

@[simp] theorem assignment_vHPort {Value : Type*} {n h v : ℕ} (c : Fin n → Value)
    (hp : Fin h → Value) (vh vb : Fin v → Value) (i : Fin v) :
    assignment c hp vh vb (vHPort i) = vh i := by
  simp only [assignment, vHPort, Fin.addCases_left, Fin.addCases_right]

@[simp] theorem assignment_vBPort {Value : Type*} {n h v : ℕ} (c : Fin n → Value)
    (hp : Fin h → Value) (vh vb : Fin v → Value) (i : Fin v) :
    assignment c hp vh vb (vBPort i) = vb i := by
  simp only [assignment, vBPort, Fin.addCases_right]

def cellRoles {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (i : Fin n) : Finset Kind :=
  S.masters.filter fun k =>
    (∀ j, W.vSource j = i → k ∈ S.kSources) ∧
      (∀ j, W.vTarget j = i → k ∈ S.timeCenters)

def roles {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v) :
    Fin (count n h v) → Finset Kind :=
  assignment (cellRoles S W) (fun _ => S.horizontals)
    (fun _ => S.horizontals ∩ S.timeHorizontals) (fun _ => S.outputs)

def hEdges {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (i : Fin h) : Finset (Edge (Block := Block) (count n h v)) :=
  {(S.jc, (cell (W.hSource i), hPort i)), (S.rc, (hPort i, cell (W.hTarget i)))}

def vEdges {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (i : Fin v) : Finset (Edge (Block := Block) (count n h v)) :=
  {(S.jc, (cell (W.vSource i), vHPort i)), (S.kc, (cell (W.vSource i), vBPort i)),
    (S.time, (cell (W.vTarget i), vHPort i)), (S.time, (cell (W.vTarget i), vBPort i))}

def physicalEdges {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v) :
    Finset (Edge (Block := Block) (count n h v)) :=
  Finset.univ.biUnion (hEdges S W) ∪ Finset.univ.biUnion (vEdges S W)

abbrev tableError {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (ks : Fin (count n h v) → Kind) : Pattern Kind Block where
  count := count n h v
  atoms := declarationAtoms ks ∪ relationAtoms (physicalEdges S W)

def cellLabels {n h v : ℕ} (ks : Fin (count n h v) → Kind) : Fin n → Kind :=
  fun i => ks (cell (h := h) (v := v) i)

def logicalFamily {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) : Finset (Pattern Kind Block) :=
  generated ((assignments (roles S W)).filter (fun ks => cellLabels (h := h) (v := v) ks ∉ allowed))
    (tableError S W)

def family {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) : Finset (Pattern Kind Block) :=
  expand (logicalFamily S W allowed)

omit [Fintype Kind] in
theorem tableError_positive {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (ks : Fin (count n h v) → Kind) : Positive (tableError S W ks) := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    trivial
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    trivial

theorem family_positive {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) : ∀ Q ∈ family S W allowed, Positive Q := by
  apply DecodedPositiveIdentifications.positive_expand
  intro Q hQ
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hQ
  exact tableError_positive S W ks

theorem family_count_le {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) (Q : Pattern Kind Block)
    (hQ : Q ∈ family S W allowed) : Q.count ≤ count n h v := by
  apply expanded_count_le (logicalFamily S W allowed) (count n h v) _ Q hQ
  intro P hP
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hP
  exact le_rfl

omit [DecidableEq Kind] [Fintype Kind] in
theorem physicalEdges_card_le {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v) :
    (physicalEdges S W).card ≤ 2*h + 4*v := by
  have hh (i : Fin h) : (hEdges S W i).card ≤ 2 := by
    exact Finset.card_insert_le _ _ |>.trans (by simp)
  have hv (i : Fin v) : (vEdges S W i).card ≤ 4 := by
    unfold vEdges
    repeat first | apply Nat.le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
    simp
  have hh' : (Finset.univ.biUnion (hEdges S W)).card ≤ 2*h := by
    apply Finset.card_biUnion_le.trans
    calc
      ∑ i : Fin h, (hEdges S W i).card ≤ ∑ _ : Fin h, 2 := Finset.sum_le_sum (fun i _ => hh i)
      _ = 2*h := by simp [Nat.mul_comm]
  have hv' : (Finset.univ.biUnion (vEdges S W)).card ≤ 4*v := by
    apply Finset.card_biUnion_le.trans
    calc
      ∑ i : Fin v, (vEdges S W i).card ≤ ∑ _ : Fin v, 4 := Finset.sum_le_sum (fun i _ => hv i)
      _ = 4*v := by simp [Nat.mul_comm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hh' hv')

omit [Fintype Kind] in
theorem tableError_atoms_le {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (ks : Fin (count n h v) → Kind) :
    (tableError S W ks).atoms.card ≤ count n h v + 2*h + 4*v := by
  have hd : (declarationAtoms (Block := Block) ks).card ≤ count n h v :=
    Finset.card_image_le.trans (by simp)
  have he : (relationAtoms (Kind := Kind) (physicalEdges S W)).card ≤ 2*h+4*v :=
    Finset.card_image_le.trans (physicalEdges_card_le S W)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem family_atoms_le {n h v : ℕ} (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) (Q : Pattern Kind Block)
    (hQ : Q ∈ family S W allowed) : Q.atoms.card ≤ count n h v + 2*h + 4*v := by
  obtain ⟨P, hP, hPQ⟩ := (mem_expand (logicalFamily S W allowed) Q).mp hQ
  have hp : P.atoms.card ≤ count n h v + 2*h + 4*v := by
    obtain ⟨ks, _, hks⟩ := (mem_generated
      ((assignments (roles S W)).filter
        (fun ks => cellLabels (h := h) (v := v) ks ∉ allowed))
      (tableError S W) P).mp hP
    rw [← hks]
    exact tableError_atoms_le S W ks
  exact (quotient_atoms_card_le P Q hPQ).trans hp

/-- A present horizontal prefix of length k, including its starting cell. -/
def prefixWindow (k : ℕ) : Window (k+1) k 0 where
  hSource i := i.castSucc
  hTarget i := i.succ
  vSource := Fin.elim0
  vTarget := Fin.elim0

/-- The standard radius-one update: three old cells and the new middle cell. -/
def radiusOne : Window 4 2 1 where
  hSource := ![0,1]
  hTarget := ![1,2]
  vSource := ![1]
  vTarget := ![3]

end TuranUniversality.StructuralThree.CausalWindowGrammar
