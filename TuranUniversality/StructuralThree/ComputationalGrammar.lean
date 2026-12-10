module

public import TuranUniversality.StructuralThree.DecodedPositiveIdentifications

@[expose] public section

/-! # The finite physical computational rule catalogue

The input describes the actual declared master, horizontal-port and output
types, the two permitted state-copy relations, and the four computational
root blocks. The list below explicitly forbids both forks in each ordinary
matching, each time-star capacity violation, both copied-state errors, and
both five-position coherence errors. Logical positions may coincide unless
an edge, a type declaration or the stated inequality prevents this. The
exported catalogue enumerates every compatible identification.

The remaining causal windows, local transition rules, commuting squares,
prefix rules and phase rules are separate parts of the physical grammar.
-/

namespace TuranUniversality.StructuralThree.ComputationalGrammar

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedPositiveCertificates

universe w t

/-- Finite type domains and actual root blocks. Horizontal types include
terminal states; `timeHorizontals` contains only nonterminal states, and
`timeCenters` contains only noninitial master states. `kSources` is the
prescribed Kc source domain, excluding terminal masters in the physical schema. -/
structure Schema (Kind : Type w) (Block : Type t) where
  masters : Finset Kind
  horizontals : Finset Kind
  kSources : Finset Kind
  outputs : Finset Kind
  timeCenters : Finset Kind
  timeHorizontals : Finset Kind
  jCopies : Finset (Kind × Kind)
  kCopies : Finset (Kind × Kind)
  jc : Block
  rc : Block
  kc : Block
  time : Block

variable {Kind : Type w} {Block : Type t}
  [DecidableEq Kind] [DecidableEq Block] [Fintype Kind]

/-- A directed capacity domain; raw root incidence is symmetric, so reverse
capacities exchange the two declared type sets. -/
structure CapacitySpec (Kind : Type w) (Block : Type t) where
  sources : Finset Kind
  targets : Finset Kind
  block : Block

/-- Both directions of Jc, Rc and Kc, followed by the two time-leaf kinds
and their reverse capacities. A center may have one leaf of each kind. -/
def capacitySpecs (S : Schema Kind Block) : Fin 10 → CapacitySpec Kind Block :=
  ![⟨S.masters, S.horizontals, S.jc⟩,
    ⟨S.horizontals, S.masters, S.jc⟩,
    ⟨S.horizontals, S.masters, S.rc⟩,
    ⟨S.masters, S.horizontals, S.rc⟩,
    ⟨S.kSources, S.outputs, S.kc⟩,
    ⟨S.outputs, S.kSources, S.kc⟩,
    ⟨S.timeCenters, S.timeHorizontals, S.time⟩,
    ⟨S.timeHorizontals, S.timeCenters, S.time⟩,
    ⟨S.timeCenters, S.outputs, S.time⟩,
    ⟨S.outputs, S.timeCenters, S.time⟩]

/-- Enumerate the declared type at every role, retaining its actual domain. -/
def assignments {n : ℕ} (roles : Fin n → Finset Kind) : Finset (Fin n → Kind) :=
  Finset.univ.filter (fun ks => ∀ i, ks i ∈ roles i)

@[simp] theorem mem_assignments {n : ℕ} (roles : Fin n → Finset Kind)
    (ks : Fin n → Kind) : ks ∈ assignments roles ↔ ∀ i, ks i ∈ roles i := by
  simp [assignments]

theorem assignments_card_le {n : ℕ} (roles : Fin n → Finset Kind) :
    (assignments roles).card ≤ Fintype.card Kind ^ n := by
  calc
    (assignments roles).card ≤ Fintype.card (Fin n → Kind) := Finset.card_le_univ _
    _ = _ := by simp

def forkAtoms (ks : Fin 3 → Kind) (b : Block) : Finset (Atom Kind Block 3) :=
  {.declared 0 (ks 0), .declared 1 (ks 1), .declared 2 (ks 2),
    .relation b 0 1, .relation b 0 2, .distinct 1 2}

abbrev fork (ks : Fin 3 → Kind) (b : Block) : Pattern Kind Block where
  count := 3
  atoms := forkAtoms ks b

/-- Only an unequal pair of neighbors is forbidden. Explicit separation
keeps the rule correct after compatible logical-role identifications. -/
def capacityFamily (C : CapacitySpec Kind Block) : Finset (Pattern Kind Block) :=
  generated (assignments ![C.sources, C.targets, C.targets]) (fun ks => fork ks C.block)

def copyErrorAtoms (ks : Fin 2 → Kind) (b : Block) : Finset (Atom Kind Block 2) :=
  {.declared 0 (ks 0), .declared 1 (ks 1), .relation b 0 1}

abbrev copyError (ks : Fin 2 → Kind) (b : Block) : Pattern Kind Block where
  count := 2
  atoms := copyErrorAtoms ks b

/-- Every disallowed state pair in the prescribed matching domain. -/
def copyFamily (sources targets : Finset Kind) (allowed : Finset (Kind × Kind))
    (b : Block) : Finset (Pattern Kind Block) :=
  generated ((assignments ![sources, targets]).filter (fun ks => (ks 0, ks 1) ∉ allowed))
    (fun ks => copyError ks b)

def forwardAtoms (S : Schema Kind Block) (ks : Fin 5 → Kind) :
    Finset (Atom Kind Block 5) :=
  {.declared 0 (ks 0), .declared 1 (ks 1), .declared 2 (ks 2),
    .declared 3 (ks 3), .declared 4 (ks 4),
    .relation S.jc 0 1, .relation S.kc 0 2,
    .relation S.time 3 1, .relation S.time 4 2, .distinct 3 4}

/-- A source's two unit-attached leaves have distinct time centers. -/
abbrev forwardError (S : Schema Kind Block) (ks : Fin 5 → Kind) : Pattern Kind Block where
  count := 5
  atoms := forwardAtoms S ks

def forwardRoles (S : Schema Kind Block) : Fin 5 → Finset Kind :=
  ![S.kSources, S.timeHorizontals, S.outputs, S.timeCenters, S.timeCenters]

def forwardFamily (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  generated (assignments (forwardRoles S)) (forwardError S)

def reverseAtoms (S : Schema Kind Block) (ks : Fin 5 → Kind) :
    Finset (Atom Kind Block 5) :=
  {.declared 0 (ks 0), .declared 1 (ks 1), .declared 2 (ks 2),
    .declared 3 (ks 3), .declared 4 (ks 4),
    .relation S.jc 0 2, .relation S.kc 1 3,
    .relation S.time 4 2, .relation S.time 4 3, .distinct 0 1}

/-- A center's two leaves have distinct unit sources. -/
abbrev reverseError (S : Schema Kind Block) (ks : Fin 5 → Kind) : Pattern Kind Block where
  count := 5
  atoms := reverseAtoms S ks

def reverseRoles (S : Schema Kind Block) : Fin 5 → Finset Kind :=
  ![S.masters, S.kSources, S.timeHorizontals, S.outputs, S.timeCenters]

def reverseFamily (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  generated (assignments (reverseRoles S)) (reverseError S)

def leafPairAtoms (S : Schema Kind Block) (ks : Fin 3 → Kind) :
    Finset (Atom Kind Block 3) :=
  {.declared 0 (ks 0), .declared 1 (ks 1), .declared 2 (ks 2),
    .relation S.time 0 1, .relation S.time 0 2, .relation S.time 1 2}

/-- The two leaves of a common time star have a forbidden time incidence. -/
abbrev leafPairError (S : Schema Kind Block) (ks : Fin 3 → Kind) : Pattern Kind Block where
  count := 3
  atoms := leafPairAtoms S ks

def leafPairRoles (S : Schema Kind Block) : Fin 3 → Finset Kind :=
  ![S.timeCenters, S.timeHorizontals, S.outputs]

def leafPairFamily (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  generated (assignments (leafPairRoles S)) (leafPairError S)

def capacities (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  Finset.univ.biUnion (fun i : Fin 10 => capacityFamily (capacitySpecs S i))

/-- The complete finite list of the ten capacities, two copy constraints
and two coherence constraints, before core identifications. -/
def logicalCatalogue (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  capacities S ∪
    copyFamily S.masters S.horizontals S.jCopies S.jc ∪
    copyFamily S.kSources S.outputs S.kCopies S.kc ∪
    forwardFamily S ∪ reverseFamily S ∪ leafPairFamily S

/-- Actual fully guarded patterns, with every compatible identification
of the logical roles enumerated by a finite computation. -/
def catalogue (S : Schema Kind Block) : Finset (Pattern Kind Block) :=
  expand (logicalCatalogue S)

omit [Fintype Kind] in
theorem fork_positive (ks : Fin 3 → Kind) (b : Block) : Positive (fork ks b) := by
  intro A hA
  simp only [fork, forkAtoms, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

omit [Fintype Kind] in
theorem copyError_positive (ks : Fin 2 → Kind) (b : Block) :
    Positive (copyError ks b) := by
  intro A hA
  simp only [copyError, copyErrorAtoms, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl <;> trivial

omit [Fintype Kind] in
theorem forwardError_positive (S : Schema Kind Block) (ks : Fin 5 → Kind) :
    Positive (forwardError S ks) := by
  intro A hA
  simp only [forwardError, forwardAtoms, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

omit [Fintype Kind] in
theorem reverseError_positive (S : Schema Kind Block) (ks : Fin 5 → Kind) :
    Positive (reverseError S ks) := by
  intro A hA
  simp only [reverseError, reverseAtoms, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

omit [Fintype Kind] in
theorem leafPairError_positive (S : Schema Kind Block) (ks : Fin 3 → Kind) :
    Positive (leafPairError S ks) := by
  intro A hA
  simp only [leafPairError, leafPairAtoms, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem logicalCatalogue_positive (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ logicalCatalogue S) : Positive P := by
  simp only [logicalCatalogue, Finset.mem_union] at hP
  rcases hP with ((((hP | hP) | hP) | hP) | hP) | hP
  · obtain ⟨i, _, hP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact fork_positive ks _
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact copyError_positive ks _
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact copyError_positive ks _
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact forwardError_positive S ks
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact reverseError_positive S ks
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact leafPairError_positive S ks

/-- No candidate-membership or absent-edge tests occur in the output. -/
theorem catalogue_positive (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ catalogue S) : Positive P :=
  DecodedPositiveIdentifications.positive_expand (logicalCatalogue S)
    (logicalCatalogue_positive S) P hP

theorem logicalCatalogue_count_le (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ logicalCatalogue S) : P.count ≤ 5 := by
  simp only [logicalCatalogue, Finset.mem_union] at hP
  rcases hP with ((((hP | hP) | hP) | hP) | hP) | hP
  · obtain ⟨i, _, hP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    change 3 ≤ 5
    decide
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    change 2 ≤ 5
    decide
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    change 2 ≤ 5
    decide
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact le_rfl
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    exact le_rfl
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    change 3 ≤ 5
    decide

/-- Every expanded witness has at most five data positions. -/
theorem catalogue_count_le (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ catalogue S) : P.count ≤ 5 :=
  expanded_count_le (logicalCatalogue S) 5 (logicalCatalogue_count_le S) P hP

omit [Fintype Kind] in
theorem atom_insert_card_le {n m : ℕ} (a : Atom Kind Block n)
    (A : Finset (Atom Kind Block n)) (h : A.card ≤ m) : (insert a A).card ≤ m + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h 1)

/-- Five declarations, four relations and one stated inequality suffice
for either coherence error; every other rule has fewer atoms. -/
theorem logicalCatalogue_atoms_card_le (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ logicalCatalogue S) : P.atoms.card ≤ 10 := by
  simp only [logicalCatalogue, Finset.mem_union] at hP
  rcases hP with ((((hP | hP) | hP) | hP) | hP) | hP
  · obtain ⟨i, _, hP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [fork, forkAtoms]
    repeat' apply atom_insert_card_le
    simp
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [copyError, copyErrorAtoms]
    repeat' apply atom_insert_card_le
    simp
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [copyError, copyErrorAtoms]
    repeat' apply atom_insert_card_le
    simp
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [forwardError, forwardAtoms]
    repeat' apply atom_insert_card_le
    simp
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [reverseError, reverseAtoms]
    repeat' apply atom_insert_card_le
    simp
  · obtain ⟨ks, _, rfl⟩ := (mem_generated _ _ P).mp hP
    simp only [leafPairError, leafPairAtoms]
    repeat' apply atom_insert_card_le
    simp

/-- Compatible position identifications cannot increase the atom count. -/
theorem catalogue_atoms_card_le (S : Schema Kind Block) (P : Pattern Kind Block)
    (hP : P ∈ catalogue S) : P.atoms.card ≤ 10 := by
  obtain ⟨Q, hQ, hQP⟩ := (mem_expand (logicalCatalogue S) P).mp hP
  exact (quotient_atoms_card_le Q P hQP).trans (logicalCatalogue_atoms_card_le S Q hQ)

theorem capacityFamily_card_le (C : CapacitySpec Kind Block) :
    (capacityFamily C).card ≤ Fintype.card Kind ^ 3 :=
  (generated_card_le _ _).trans (assignments_card_le _)

theorem copyFamily_card_le (sources targets : Finset Kind)
    (allowed : Finset (Kind × Kind)) (b : Block) :
    (copyFamily sources targets allowed b).card ≤ Fintype.card Kind ^ 2 :=
  (generated_card_le _ _).trans ((Finset.card_filter_le _ _).trans (assignments_card_le _))

theorem logicalCatalogue_card_le (S : Schema Kind Block) :
    (logicalCatalogue S).card ≤
      11 * Fintype.card Kind ^ 3 + 2 * Fintype.card Kind ^ 2 + 2 * Fintype.card Kind ^ 5 := by
  have hc : (capacities S).card ≤ 10 * Fintype.card Kind ^ 3 := by
    calc
      (capacities S).card ≤ ∑ i : Fin 10, (capacityFamily (capacitySpecs S i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 10, Fintype.card Kind ^ 3 :=
        Finset.sum_le_sum (fun i _ => capacityFamily_card_le _)
      _ = _ := by simp
  have hf : (forwardFamily S).card ≤ Fintype.card Kind ^ 5 :=
    (generated_card_le _ _).trans (assignments_card_le _)
  have hr : (reverseFamily S).card ≤ Fintype.card Kind ^ 5 :=
    (generated_card_le _ _).trans (assignments_card_le _)
  have hl : (leafPairFamily S).card ≤ Fintype.card Kind ^ 3 :=
    (generated_card_le _ _).trans (assignments_card_le _)
  have hj := copyFamily_card_le S.masters S.horizontals S.jCopies S.jc
  have hk := copyFamily_card_le S.kSources S.outputs S.kCopies S.kc
  calc
    (logicalCatalogue S).card ≤ (((capacities S).card +
        (copyFamily S.masters S.horizontals S.jCopies S.jc).card) +
        (copyFamily S.kSources S.outputs S.kCopies S.kc).card) +
        (forwardFamily S).card + (reverseFamily S).card + (leafPairFamily S).card := by
      unfold logicalCatalogue
      calc
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ _ := Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _
    _ ≤ _ := by omega

/-- A numerical bound independent of which states or root copies realize
the roles. Each five-position rule has at most `6 * 5^5` identifications. -/
theorem catalogue_card_le (S : Schema Kind Block) :
    (catalogue S).card ≤ 18750 *
      (11 * Fintype.card Kind ^ 3 + 2 * Fintype.card Kind ^ 2 + 2 * Fintype.card Kind ^ 5) := by
  calc
    (catalogue S).card ≤ ∑ P ∈ logicalCatalogue S, (P.count + 1) * P.count ^ P.count :=
      expand_card_le _
    _ ≤ ∑ _P ∈ logicalCatalogue S, 18750 := by
      apply Finset.sum_le_sum
      intro P hP
      have h := logicalCatalogue_count_le S P hP
      interval_cases hPcount : P.count <;> norm_num
    _ = 18750 * (logicalCatalogue S).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 18750 (logicalCatalogue_card_le S)

end TuranUniversality.StructuralThree.ComputationalGrammar
