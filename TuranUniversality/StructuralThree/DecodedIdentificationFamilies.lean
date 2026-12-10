module

public import TuranUniversality.StructuralThree.DecodedIdentifications
public import TuranUniversality.StructuralThree.DecodedPatternFamilies

@[expose] public section

/-! # Finite pattern families after all compatible core identifications

The catalogue is an actual computable finite image of the bounded map
enumeration. Its occurrence predicate is equivalent to the interpretation
which permits logical roles to coincide, and its orders never increase.
This combines arbitrary finite lists without a classical equality oracle
for dependent patterns. Machine-specific rule generation and named-root
elimination remain separate obligations.
-/

namespace TuranUniversality.StructuralThree.DecodedIdentificationFamilies

open DecodedGuardedPatterns DecodedIdentifications

universe u v w t
variable {Kind : Type w} {Block : Type t} [DecidableEq Kind] [DecidableEq Block]

/-- All quotient patterns obtained from compatible surjective identifications. -/
def quotients (P : Pattern Kind Block) : Finset (Pattern Kind Block) :=
  DecodedPatternFamilies.generated (identifications P) (fun q => reindex P q.2)

@[simp] theorem mem_quotients (P Q : Pattern Kind Block) :
    Q ∈ quotients P ↔ ∃ q ∈ identifications P, reindex P q.2 = Q :=
  DecodedPatternFamilies.mem_generated _ _ Q

theorem quotients_card_le (P : Pattern Kind Block) :
    (quotients P).card ≤ (P.count + 1) * P.count ^ P.count :=
  (DecodedPatternFamilies.generated_card_le _ _).trans (identifications_card_le P)

/-- Identifying positions does not increase the pattern order. -/
theorem quotient_count_le (P Q : Pattern Kind Block) (hQ : Q ∈ quotients P) :
    Q.count ≤ P.count := by
  obtain ⟨q, _, rfl⟩ := (mem_quotients P Q).mp hQ
  exact identification_count_le P q

/-- Duplicate reindexed atoms are removed by the actual finite image. -/
theorem quotient_atoms_card_le (P Q : Pattern Kind Block) (hQ : Q ∈ quotients P) :
    Q.atoms.card ≤ P.atoms.card := by
  obtain ⟨q, _, rfl⟩ := (mem_quotients P Q).mp hQ
  exact reindex_atoms_card_le P q.2

/-- Expand an entire finite logical rule list by all compatible identifications. -/
def expand (L : Finset (Pattern Kind Block)) : Finset (Pattern Kind Block) :=
  L.biUnion quotients

@[simp] theorem mem_expand (L : Finset (Pattern Kind Block)) (Q : Pattern Kind Block) :
    Q ∈ expand L ↔ ∃ P ∈ L, Q ∈ quotients P := Finset.mem_biUnion

/-- Explicit computable list-size bound, without assuming a nonempty core. -/
theorem expand_card_le (L : Finset (Pattern Kind Block)) :
    (expand L).card ≤ ∑ P ∈ L, (P.count + 1) * P.count ^ P.count := by
  calc
    (expand L).card ≤ ∑ P ∈ L, (quotients P).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun P _ => quotients_card_le P)

theorem expanded_count_le (L : Finset (Pattern Kind Block)) (N : ℕ)
    (hL : ∀ P ∈ L, P.count ≤ N) (Q : Pattern Kind Block) (hQ : Q ∈ expand L) :
    Q.count ≤ N := by
  obtain ⟨P, hP, hPQ⟩ := (mem_expand L Q).mp hQ
  exact (quotient_count_le P Q hPQ).trans (hL P hP)

/-- Existing fully guarded rules keep all of their original distinctness
when passed through the logical-role identification mechanism. -/
def strictExpansion (L : Finset (Pattern Kind Block)) : Finset (Pattern Kind Block) :=
  L.biUnion (fun P => quotients (separateAll P))

@[simp] theorem mem_strictExpansion (L : Finset (Pattern Kind Block))
    (Q : Pattern Kind Block) :
    Q ∈ strictExpansion L ↔ ∃ P ∈ L, Q ∈ quotients (separateAll P) := Finset.mem_biUnion

theorem strictExpansion_card_le (L : Finset (Pattern Kind Block)) :
    (strictExpansion L).card ≤ ∑ P ∈ L, (P.count + 1) * P.count ^ P.count := by
  calc
    (strictExpansion L).card ≤ ∑ P ∈ L, (quotients (separateAll P)).card :=
      Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun P _ => quotients_card_le (separateAll P))

theorem strictExpansion_count_le (L : Finset (Pattern Kind Block)) (N : ℕ)
    (hL : ∀ P ∈ L, P.count ≤ N) (Q : Pattern Kind Block) (hQ : Q ∈ strictExpansion L) :
    Q.count ≤ N := by
  obtain ⟨P, hP, hPQ⟩ := (mem_strictExpansion L Q).mp hQ
  exact (quotient_count_le (separateAll P) Q hPQ).trans (hL P hP)

theorem strictQuotient_atoms_card_le (P Q : Pattern Kind Block)
    (hQ : Q ∈ quotients (separateAll P)) : Q.atoms.card ≤ P.atoms.card + P.count ^ 2 :=
  (quotient_atoms_card_le (separateAll P) Q hQ).trans (separateAll_atoms_card_le P)

variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]

/-- The finite quotient catalogue is complete for every logical-role witness. -/
theorem weakOccurs_iff_quotient
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) :
    WeakOccurs E block G J P ↔ ∃ Q ∈ quotients P, Occurs E block G J Q := by
  rw [weakOccurs_iff_identification]
  constructor
  · rintro ⟨q, hq, hocc⟩
    exact ⟨reindex P q.2, (mem_quotients P _).mpr ⟨q, hq, rfl⟩, hocc⟩
  · rintro ⟨Q, hQ, hocc⟩
    obtain ⟨q, hq, rfl⟩ := (mem_quotients P Q).mp hQ
    exact ⟨q, hq, hocc⟩

/-- Avoid every original logical rule, allowing compatible role coincidences. -/
def WeakFree (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ P ∈ L, ¬ WeakOccurs E block G J P

/-- The fully guarded finite expansion expresses exactly the original
logical list with compatible identifications, in both directions. -/
theorem weakFree_iff_expand
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) :
    WeakFree E block L G J ↔ Free E block (expand L) G J := by
  constructor
  · intro h Q hQ hocc
    obtain ⟨P, hP, hPQ⟩ := (mem_expand L Q).mp hQ
    exact h P hP ((weakOccurs_iff_quotient E block G J P).mpr ⟨Q, hPQ, hocc⟩)
  · intro h P hP hocc
    obtain ⟨Q, hQ, hQocc⟩ := (weakOccurs_iff_quotient E block G J P).mp hocc
    exact h Q ((mem_expand L Q).mpr ⟨P, hP, hQ⟩) hQocc

/-- Full equivalence for an existing fully guarded rule family. The
explicit-separation step prevents new witnesses with identified leaves. -/
theorem free_strictExpansion_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) :
    Free E block (strictExpansion L) G J ↔ Free E block L G J := by
  constructor
  · intro h P hP hocc
    have hw := (weakOccurs_separateAll_iff E block G J P).mpr hocc
    obtain ⟨Q, hQ, hQocc⟩ := (weakOccurs_iff_quotient E block G J (separateAll P)).mp hw
    exact h Q ((mem_strictExpansion L Q).mpr ⟨P, hP, hQ⟩) hQocc
  · intro h Q hQ hocc
    obtain ⟨P, hP, hPQ⟩ := (mem_strictExpansion L Q).mp hQ
    have hw := (weakOccurs_iff_quotient E block G J (separateAll P)).mpr ⟨Q, hPQ, hocc⟩
    exact h P hP ((weakOccurs_separateAll_iff E block G J P).mp hw)

section Clone

variable [Fintype Roots] [Fintype Data]

/-- The identification-aware interpretation inherits actual row-clone
legality from its proved finite fully guarded expansion. -/
theorem weakFree_clone
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : EndpointPatternLegality.HasInnerEdge J (Sum.inr picked))
    (hfree : WeakFree E block L G J) :
    WeakFree E block L (GuardedRootClone.graph G U picked) J := by
  apply (weakFree_iff_expand E block L _ J).mpr
  exact DecodedGuardedPatterns.free_clone E block (expand L) G J U picked hJ hp
    ((weakFree_iff_expand E block L G J).mp hfree)

end Clone

end TuranUniversality.StructuralThree.DecodedIdentificationFamilies
