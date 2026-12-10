module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-!
# Finite independent root choices for guarded decoded patterns

Each required core guard and each relation atom actually present in a pattern
gets its own root occurrence. A root assignment selects an independent actual
root for every occurrence. There are no unused root positions and no default
root, so the equivalence also covers an empty root type.

Candidate, declared-type, endpoint and inequality atoms retain their existing
semantic interpretation. This file gives a finite expansion of existential
root witnesses, not an unlabelled forbidden-hypergraph compiler or positive
certificate construction for the remaining atoms.
-/

namespace TuranUniversality.StructuralThree.DecodedRootChoices

open DecodedGuardedPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Kind] [DecidableEq Block]

/-- Only relation atoms require an additional named root occurrence. -/
def isRelation {n : ℕ} : Atom Kind Block n → Bool
  | .relation _ _ _ => true
  | _ => false

/-- Exactly the guards required by `CoreGuarded`, with no diagonal slots. -/
def guardPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

@[simp] theorem mem_guardPairs {n : ℕ} (p : Fin n × Fin n) :
    p ∈ guardPairs n ↔ p.1 ≠ p.2 := by
  simp [guardPairs]

/-- Exactly the relation atoms which occur in the given finite pattern. -/
def relationAtoms (P : Pattern Kind Block) : Finset (Atom Kind Block P.count) :=
  P.atoms.filter fun a => isRelation a

omit [DecidableEq Kind] [DecidableEq Block] in
@[simp] theorem mem_relationAtoms (P : Pattern Kind Block) (a : Atom Kind Block P.count) :
    a ∈ relationAtoms P ↔ a ∈ P.atoms ∧ isRelation a = true := by
  simp [relationAtoms]

/-- Root occurrences, with guard and relation occurrences kept independent. -/
abbrev Occurrence (P : Pattern Kind Block) :=
  ↥(guardPairs P.count) ⊕ ↥(relationAtoms P)

section Semantics

variable [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]

/-- The actual root-edge witness for a relation atom; other atoms have no
such witness and never belong to `relationAtoms`. -/
def AtomRootWitness {n : ℕ} (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (f : Fin n → Data) :
    Atom Kind Block n → Roots → Prop
  | .relation b a c, i => block i = b ∧
      ({Sum.inl i, Sum.inr (f a), Sum.inr (f c)} : Finset (Roots ⊕ Data)) ∈ G.edges
  | _, _ => False

omit [DecidableEq Block] in
theorem exists_atomRootWitness_iff {n : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (f : Fin n → Data)
    (a : Atom Kind Block n) (ha : isRelation a = true) :
    (∃ i : Roots, AtomRootWitness block G f a i) ↔ Holds E block G J f a := by
  cases a <;> simp_all [isRelation, AtomRootWitness, Holds, DecodedGuardedPatterns.Relation]

/-- One chosen root must witness the specific occurrence assigned to it. -/
def WitnessAt (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) (f : Fin P.count → Data) : Occurrence P → Roots → Prop
  | .inl q, i =>
      ({Sum.inl i, Sum.inr (f q.val.1), Sum.inr (f q.val.2)} :
        Finset (Roots ⊕ Data)) ∈ G.edges
  | .inr a, i => AtomRootWitness block G f a.val i

/-- A concrete root assignment and the still-semantic nonrelation atoms. -/
def Realizes (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (f : Fin P.count → Data) (rho : Occurrence P → Roots) : Prop :=
  (∀ o : Occurrence P, WitnessAt block G P f o (rho o)) ∧
    ∀ a ∈ P.atoms, isRelation a = false → Holds E block G J f a

omit [DecidableEq Block] in
/-- Existential decoded witnesses are exactly independently rooted witnesses.
Neither direction needs an inhabited root type. -/
theorem occurs_iff_rootChoices
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) :
    Occurs E block G J P ↔
      ∃ f : Fin P.count → Data, ∃ rho : Occurrence P → Roots,
        Realizes E block G J P f rho := by
  classical
  constructor
  · rintro ⟨f, hguard, hatoms⟩
    have hwitness : ∀ o : Occurrence P, ∃ i : Roots, WitnessAt block G P f o i := by
      intro o
      rcases o with q | a
      · exact hguard q.val.1 q.val.2 ((mem_guardPairs q.val).mp q.property)
      · have ha := (mem_relationAtoms P a.val).mp a.property
        exact (exists_atomRootWitness_iff E block G J f a.val ha.2).mpr (hatoms a.val ha.1)
    choose rho hrho using hwitness
    exact ⟨f, rho, hrho, fun a ha _ => hatoms a ha⟩
  · rintro ⟨f, rho, hroots, hother⟩
    refine ⟨f, ?_, ?_⟩
    · intro a c hac
      let q : ↥(guardPairs P.count) := ⟨(a, c), (mem_guardPairs (a, c)).mpr hac⟩
      exact ⟨rho (.inl q), hroots (.inl q)⟩
    · intro a ha
      cases hrel : isRelation a with
      | false => exact hother a ha hrel
      | true =>
          let q : ↥(relationAtoms P) := ⟨a, (mem_relationAtoms P a).mpr ⟨ha, hrel⟩⟩
          apply (exists_atomRootWitness_iff E block G J f a hrel).mp
          exact ⟨rho (.inr q), hroots (.inr q)⟩

end Semantics

variable [Fintype Roots]

/-- An actual finite enumeration of all independent root assignments. -/
def choices (P : Pattern Kind Block) : Finset (Occurrence P → Roots) := Finset.univ

@[simp] theorem mem_choices (P : Pattern Kind Block) (rho : Occurrence P → Roots) :
    rho ∈ choices P := Finset.mem_univ _

/-- The finite list of root choices is complete for occurrence testing. -/
theorem occurs_iff_choice_mem [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) :
    Occurs E block G J P ↔
      ∃ rho ∈ choices P, ∃ f : Fin P.count → Data, Realizes E block G J P f rho := by
  rw [occurs_iff_rootChoices]
  constructor
  · rintro ⟨f, rho, h⟩
    exact ⟨rho, mem_choices P rho, f, h⟩
  · rintro ⟨rho, _, f, h⟩
    exact ⟨f, rho, h⟩

/-- The exact number of independently rooted expansions, including `0 ^ 0`. -/
theorem choices_card (P : Pattern Kind Block) :
    (choices (Roots := Roots) P).card = Fintype.card Roots ^ Fintype.card (Occurrence P) := by
  simp [choices]

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Roots] in
/-- Required guard slots and actual relation slots have this explicit bound. -/
theorem occurrence_card_le (P : Pattern Kind Block) :
    Fintype.card (Occurrence P) ≤ P.count ^ 2 + P.atoms.card := by
  change Fintype.card (↥(guardPairs P.count) ⊕ ↥(relationAtoms P)) ≤ _
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  calc
    _ ≤ (Finset.univ : Finset (Fin P.count × Fin P.count)).card + P.atoms.card :=
      Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    _ = _ := by simp [pow_two]

/-- A uniform bound that remains correct when the root type is empty. -/
theorem choices_card_le (P : Pattern Kind Block) :
    (choices (Roots := Roots) P).card ≤
      (max 1 (Fintype.card Roots)) ^ (P.count ^ 2 + P.atoms.card) := by
  rw [choices_card]
  calc
    _ ≤ (max 1 (Fintype.card Roots)) ^ Fintype.card (Occurrence P) :=
      pow_le_pow_left' (le_max_right _ _) _
    _ ≤ _ := pow_le_pow_right' (le_max_left _ _) (occurrence_card_le P)

/-- No occurrence requires no chosen root: the empty assignment is unique,
even if there are no roots available. -/
theorem choices_card_of_no_occurrences (P : Pattern Kind Block)
    (h : Fintype.card (Occurrence P) = 0) : (choices (Roots := Roots) P).card = 1 := by
  rw [choices_card, h, pow_zero]

end TuranUniversality.StructuralThree.DecodedRootChoices
