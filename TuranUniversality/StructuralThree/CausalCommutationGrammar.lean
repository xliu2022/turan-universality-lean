module

public import TuranUniversality.StructuralThree.ComputationalGrammar

@[expose] public section

/-! # Positive finite rules for commuting computational arrows

The square uses two actual horizontal certificates and two actual four-edge
time certificates. Its two output positions alone are required to differ.
All compatible identifications of the eleven logical positions are included,
so the list also detects short or overlapping rows. A separate finite table
restricts the declared endpoint types of every present horizontal arrow.
-/

namespace TuranUniversality.StructuralThree.CausalCommutationGrammar

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedPositiveCertificates ComputationalGrammar

universe w t
variable {Kind : Type w} {Block : Type t}
  [DecidableEq Kind] [DecidableEq Block] [Fintype Kind]

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- A root-block relation with two logical endpoints. -/
abbrev Edge (n : ℕ) := Block × (Fin n × Fin n)

def declarationAtoms {n : ℕ} (ks : Fin n → Kind) : Finset (Atom Kind Block n) :=
  Finset.univ.image (fun i => .declared i (ks i))

def relationAtoms {n : ℕ} (edges : Finset (Edge (Block := Block) n)) :
    Finset (Atom Kind Block n) :=
  edges.image (fun e => .relation e.1 e.2.1 e.2.2)

/-- A positive witness to failure of equality at the two output roles. -/
abbrev equalityError {n : ℕ} (ks : Fin n → Kind)
    (edges : Finset (Edge (Block := Block) n)) (left right : Fin n) :
    Pattern Kind Block where
  count := n
  atoms := declarationAtoms ks ∪ relationAtoms edges ∪ {.distinct left right}

omit [Fintype Kind] in
theorem equalityError_positive {n : ℕ} (ks : Fin n → Kind)
    (edges : Finset (Edge (Block := Block) n)) (left right : Fin n) :
    Positive (equalityError ks edges left right) := by
  intro a ha
  simp only [equalityError, Finset.mem_union, Finset.mem_singleton] at ha
  rcases ha with (ha | ha) | rfl
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    trivial
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    trivial
  · trivial

omit [Fintype Kind] in
theorem equalityError_atoms_card_le {n : ℕ} (ks : Fin n → Kind)
    (edges : Finset (Edge (Block := Block) n)) (left right : Fin n) :
    (equalityError ks edges left right).atoms.card ≤ n + edges.card + 1 := by
  have hd : (declarationAtoms (Block := Block) ks).card ≤ n := by
    exact Finset.card_image_le.trans (by simp)
  have he : (relationAtoms (Kind := Kind) edges).card ≤ edges.card := Finset.card_image_le
  have h₁ := Finset.card_union_le (declarationAtoms ks) (relationAtoms edges)
  have h₂ := Finset.card_union_le (declarationAtoms ks ∪ relationAtoms edges)
    ({Atom.distinct left right} : Finset (Atom Kind Block n))
  change (declarationAtoms ks ∪ relationAtoms edges ∪ {_}).card ≤ _
  simp only [Finset.card_singleton] at h₂
  omega

/-- Roles 0,1,2,3,4 are x,Hx,Vx,HVx,VHx; the other six are
the independently witnessed physical ports. -/
def squareRoles (S : Schema Kind Block) : Fin 11 → Finset Kind :=
  ![S.masters ∩ S.kSources, S.masters ∩ S.kSources,
    S.masters ∩ S.timeCenters, S.masters, S.timeCenters,
    S.horizontals, S.horizontals ∩ S.timeHorizontals, S.outputs,
    S.horizontals, S.horizontals ∩ S.timeHorizontals, S.outputs]

def squareEdges (S : Schema Kind Block) : Finset (Edge (Block := Block) 11) :=
  {(S.jc, (0,5)), (S.rc, (5,1)),
    (S.jc, (0,6)), (S.kc, (0,7)), (S.time, (2,6)), (S.time, (2,7)),
    (S.jc, (2,8)), (S.rc, (8,3)),
    (S.jc, (1,9)), (S.kc, (1,10)), (S.time, (4,9)), (S.time, (4,10))}

abbrev squareError (S : Schema Kind Block) (ks : Fin 11 → Kind) : Pattern Kind Block :=
  equalityError ks (squareEdges S) 3 4

def logicalSquares (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  generated (assignments (squareRoles S)) (squareError S)

def squares (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  expand (logicalSquares S)

theorem squares_positive (S : Schema Kind Block) :
    ∀ Q ∈ squares S, Positive Q := by
  apply DecodedPositiveIdentifications.positive_expand
  intro Q hQ
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hQ
  exact equalityError_positive _ _ _ _

theorem squares_count_le (S : Schema Kind Block) (Q : Pattern Kind Block)
    (hQ : Q ∈ squares S) : Q.count ≤ 11 := by
  apply expanded_count_le (logicalSquares S) 11 _ Q hQ
  intro P hP
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hP
  exact le_rfl

omit [DecidableEq Kind] [Fintype Kind] in
theorem squareEdges_card_le (S : Schema Kind Block) : (squareEdges S).card ≤ 12 := by
  unfold squareEdges
  repeat first | apply Nat.le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
  simp

omit [Fintype Kind] in
theorem squareError_atoms_le (S : Schema Kind Block) (ks : Fin 11 → Kind) :
    (squareError S ks).atoms.card ≤ 24 := by
  have h := equalityError_atoms_card_le ks (squareEdges S) 3 4
  have he := squareEdges_card_le S
  exact h.trans (by omega)

theorem squares_atoms_le (S : Schema Kind Block) (Q : Pattern Kind Block)
    (hQ : Q ∈ squares S) : Q.atoms.card ≤ 24 := by
  obtain ⟨P, hP, hPQ⟩ := (mem_expand (logicalSquares S) Q).mp hQ
  have hp : P.atoms.card ≤ 24 := by
    obtain ⟨ks, _, hks⟩ :=
      (mem_generated (assignments (squareRoles S)) (squareError S) P).mp hP
    rw [← hks]
    exact squareError_atoms_le S ks
  exact (quotient_atoms_card_le P Q hPQ).trans hp

/-- A forbidden endpoint pair, witnessed by a complete actual H arrow. -/
abbrev horizontalError (S : Schema Kind Block) (ks : Fin 3 → Kind) : Pattern Kind Block where
  count := 3
  atoms := {.declared 0 (ks 0), .declared 1 (ks 1), .declared 2 (ks 2),
    .relation S.jc 0 1, .relation S.rc 1 2}

def horizontalRoles (S : Schema Kind Block) : Fin 3 → Finset Kind :=
  ![S.masters, S.horizontals, S.masters]

def logicalHorizontal (S : Schema Kind Block) (allowed : Finset (Kind × Kind)) :
    Finset (Pattern Kind Block) :=
  generated ((assignments (horizontalRoles S)).filter
    (fun ks => (ks 0, ks 2) ∉ allowed)) (horizontalError S)

def horizontal (S : Schema Kind Block) (allowed : Finset (Kind × Kind)) :
    Finset (Pattern Kind Block) := expand (logicalHorizontal S allowed)

omit [Fintype Kind] in
theorem horizontalError_positive (S : Schema Kind Block) (ks : Fin 3 → Kind) :
    Positive (horizontalError S ks) := by
  intro a ha
  simp only [horizontalError, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem horizontal_positive (S : Schema Kind Block) (allowed : Finset (Kind × Kind)) :
    ∀ Q ∈ horizontal S allowed, Positive Q := by
  apply DecodedPositiveIdentifications.positive_expand
  intro Q hQ
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hQ
  exact horizontalError_positive S ks

theorem horizontal_count_le (S : Schema Kind Block) (allowed : Finset (Kind × Kind))
    (Q : Pattern Kind Block) (hQ : Q ∈ horizontal S allowed) : Q.count ≤ 3 := by
  apply expanded_count_le (logicalHorizontal S allowed) 3 _ Q hQ
  intro P hP
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hP
  exact le_rfl

theorem horizontal_atoms_le (S : Schema Kind Block) (allowed : Finset (Kind × Kind))
    (Q : Pattern Kind Block) (hQ : Q ∈ horizontal S allowed) : Q.atoms.card ≤ 5 := by
  obtain ⟨P, hP, hPQ⟩ := (mem_expand _ _).mp hQ
  obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ _).mp hP
  apply (quotient_atoms_card_le _ _ hPQ).trans
  change ({_, _, _, _, _} : Finset (Atom Kind Block 3)).card ≤ 5
  repeat first | apply Nat.le_trans (Finset.card_insert_le _ _) | apply Nat.succ_le_succ
  simp

end TuranUniversality.StructuralThree.CausalCommutationGrammar
