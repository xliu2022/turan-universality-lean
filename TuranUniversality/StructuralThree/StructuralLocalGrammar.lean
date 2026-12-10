module

public import TuranUniversality.StructuralThree.StructuralPhysicalTypes
public import TuranUniversality.StructuralThree.StructuralPhaseRules
public import TuranUniversality.StructuralThree.ElementaryTypeRules
public import TuranUniversality.StructuralThree.ComputationalSemantics

@[expose] public section

/-! # Concrete local computational and phase grammar

The finite alphabet of physical types determines all elementary root-link
permissions, copied-state errors, matching and star capacities, coherence,
and phase rules. This is an actual computable list with at most five logical
core vertices per expanded witness. The causal transition, commutation and
input-prefix windows are additional obligations; they are not implicit in
this local list.
-/

namespace TuranUniversality.StructuralThree.StructuralLocalGrammar

open DecodedGuardedPatterns StructuralPhysicalTypes

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

def domain (e : Module) : Finset (Kind State terminal) :=
  (modules terminal initial seed e).leftTypes ∪ (modules terminal initial seed e).rightTypes

/-- Outside the selected module, keep the different-type baseline.
Within its domain, the subsequent matching or star rules control incidences. -/
def Allowed (b : Block) (s t : Kind State terminal) : Prop :=
  s ≠ t ∨ match b with
    | none => False
    | some e => s ∈ domain terminal initial seed e ∧ t ∈ domain terminal initial seed e

instance allowedDecidable (q : Block × Kind State terminal × Kind State terminal) :
    Decidable (Allowed terminal initial seed q.1 q.2.1 q.2.2) := by
  unfold Allowed
  cases q.1 <;> infer_instance

theorem allowed_symm (b : Block) (s t : Kind State terminal) :
    Allowed terminal initial seed b s t ↔ Allowed terminal initial seed b t s := by
  unfold Allowed
  cases b <;> simp [ne_comm, and_comm]

@[simp] theorem allowed_unindexed (s t : Kind State terminal) :
    Allowed terminal initial seed none s t ↔ s ≠ t := by
  simp [Allowed]

@[simp] theorem allowed_same_type (e : Module) (s : Kind State terminal) :
    Allowed terminal initial seed (some e) s s ↔ s ∈ domain terminal initial seed e := by
  simp [Allowed]

def permissions : Finset (Pattern (Kind State terminal) Block) :=
  ElementaryTypeRules.family (Allowed terminal initial seed)

def phaseRules : Finset (Pattern (Kind State terminal) Block) :=
  StructuralPhaseRules.family (payload terminal) (seeds terminal initial seed)
    (phase terminal) (some 4) (some 5) (some 6)

/-- The fixed local list is generated from finite state predicates alone. -/
def family : Finset (Pattern (Kind State terminal) Block) :=
  ComputationalGrammar.catalogue (schema terminal initial) ∪
    phaseRules terminal initial seed ∪ permissions terminal initial seed

theorem computational_subset : ComputationalGrammar.catalogue (schema terminal initial) ⊆
    family terminal initial seed := by
  intro Q hQ
  simp [family, hQ]

theorem phase_subset : phaseRules terminal initial seed ⊆ family terminal initial seed := by
  intro Q hQ
  simp [family, hQ]

theorem permissions_subset : permissions terminal initial seed ⊆ family terminal initial seed := by
  intro Q hQ
  simp [family, hQ]

theorem positive (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : DecodedPositiveCertificates.Positive Q := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact ComputationalGrammar.catalogue_positive (schema terminal initial) Q hQ
  · exact StructuralPhaseRules.positive_family _ _ _ _ _ _ Q hQ
  · exact ElementaryTypeRules.family_positive _ Q hQ

theorem count_le (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : Q.count ≤ 5 := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact ComputationalGrammar.catalogue_count_le (schema terminal initial) Q hQ
  · exact (StructuralPhaseRules.family_count_le _ _ _ _ _ _ Q hQ).trans (by omega)
  · have h := ElementaryTypeRules.family_count _ Q hQ
    omega

theorem atoms_le (Q : Pattern (Kind State terminal) Block)
    (hQ : Q ∈ family terminal initial seed) : Q.atoms.card ≤ 10 := by
  simp only [family, Finset.mem_union] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · exact ComputationalGrammar.catalogue_atoms_card_le (schema terminal initial) Q hQ
  · exact (StructuralPhaseRules.family_atoms_le _ _ _ _ _ _ Q hQ).trans (by omega)
  · exact (ElementaryTypeRules.family_atoms_le _ Q hQ).trans (by omega)

variable {Roots : Type v} {Data : Type w} [DecidableEq Roots] [DecidableEq Data]

theorem free_iff (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) :
    Free E block (family terminal initial seed) G I ↔
      Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G I ∧
      Free E block (phaseRules terminal initial seed) G I ∧
      Free E block (permissions terminal initial seed) G I := by
  rw [family, DecodedPatternFamilies.free_union, DecodedPatternFamilies.free_union]
  tauto

/-- Replace the computational sublist by its exact capacity, state-copy,
coherence and same-star-leaf semantics. -/
theorem free_laws_iff (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3) :
    Free E block (family terminal initial seed) G I ↔
      ComputationalSemantics.Laws E block G (schema terminal initial) ∧
      Free E block (phaseRules terminal initial seed) G I ∧
      Free E block (permissions terminal initial seed) G I := by
  rw [free_iff, ComputationalSemantics.free_catalogue_iff]

/-- Every actual decoded one-root incidence between declared types has
one of the permissions of its literal root block. -/
theorem allowed_of_free (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G I : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (family terminal initial seed) G I)
    (b : Block) (s t : Kind State terminal) (a c : Data)
    (ha : GuardedRootCode.candidates E G a = {s})
    (hc : GuardedRootCode.candidates E G c = {t}) (hr : Relation block G b a c) :
    Allowed terminal initial seed b s t :=
  (ElementaryTypeRules.free_iff (Allowed terminal initial seed) E block G I).mp
    ((free_iff terminal initial seed E block G I).mp hfree).2.2 b s t a c ha hc hr

end TuranUniversality.StructuralThree.StructuralLocalGrammar
