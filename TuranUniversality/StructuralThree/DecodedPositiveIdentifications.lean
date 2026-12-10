module

public import TuranUniversality.StructuralThree.DecodedIdentificationFamilies
public import TuranUniversality.StructuralThree.DecodedPositiveCertificates
public import TuranUniversality.StructuralThree.DecodedMatchingCatalogue
public import TuranUniversality.StructuralThree.DecodedPatternOperations

@[expose] public section

/-! # Positive finite rules after compatible position identifications

Reindexing and making positional inequalities explicit preserve the fragment
without candidate-membership atoms. The resulting finite quotient families
therefore admit the actual positive certificate expansion. This connects
logical-role witnesses to finite positive choices and proves deletion
closure, with global code legality supplied by the larger graph.
-/

namespace TuranUniversality.StructuralThree.DecodedPositiveIdentifications

open DecodedGuardedPatterns DecodedIdentifications DecodedIdentificationFamilies
  DecodedPositiveCertificates

universe u v w t
variable {Kind : Type w} {Block : Type t} [DecidableEq Kind] [DecidableEq Block]

theorem positive_reindex (P : Pattern Kind Block) {k : ℕ}
    (pi : Fin P.count → Fin k) (h : Positive P) : Positive (reindex P pi) := by
  intro a ha
  change a ∈ P.atoms.image (reindexAtom pi) at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have h' := h b hb
  cases b <;> exact h'

theorem positive_separateAll (P : Pattern Kind Block) (h : Positive P) :
    Positive (separateAll P) := by
  intro a ha
  rcases (mem_separateAll_atoms P a).mp ha with ha | ⟨i, j, _, rfl⟩
  · cases a <;> exact h _ ha
  · trivial

theorem positive_quotient (P Q : Pattern Kind Block) (h : Positive P)
    (hQ : Q ∈ quotients P) : Positive Q := by
  obtain ⟨q, _, rfl⟩ := (mem_quotients P Q).mp hQ
  exact positive_reindex P q.2 h

theorem positive_expand (L : Finset (Pattern Kind Block))
    (h : ∀ P ∈ L, Positive P) : ∀ Q ∈ expand L, Positive Q := by
  intro Q hQ
  obtain ⟨P, hP, hPQ⟩ := (mem_expand L Q).mp hQ
  exact positive_quotient P Q (h P hP) hPQ

theorem positive_strictExpansion (L : Finset (Pattern Kind Block))
    (h : ∀ P ∈ L, Positive P) : ∀ Q ∈ strictExpansion L, Positive Q := by
  intro Q hQ
  obtain ⟨P, hP, hPQ⟩ := (mem_strictExpansion L Q).mp hQ
  exact positive_quotient (separateAll P) Q (positive_separateAll P (h P hP)) hPQ

theorem positive_matchingFork (source target : Kind) (b : Block) :
    Positive (DecodedMatchingRules.matchingFork source target b) := by
  intro a ha
  change a ∈ DecodedMatchingRules.matchingForkAtoms source target b at ha
  simp only [DecodedMatchingRules.matchingForkAtoms, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem positive_singleAnchor (payload phase : Kind) (b : Block) :
    Positive (DecodedMatchingRules.singleAnchor payload phase b) := by
  intro a ha
  change a ∈ DecodedMatchingRules.singleAnchorAtoms payload phase b at ha
  simp only [DecodedMatchingRules.singleAnchorAtoms, Finset.mem_insert,
    Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem positive_fork (source first second : Kind) (b : Block) :
    Positive (DecodedMatchingCatalogue.fork source first second b) := by
  intro a ha
  change a ∈ DecodedMatchingCatalogue.forkAtoms source first second b at ha
  simp only [DecodedMatchingCatalogue.forkAtoms, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem positive_catalogue (sources targets : Finset Kind) (b : Block)
    (P : Pattern Kind Block) (hP : P ∈ DecodedMatchingCatalogue.catalogue sources targets b) :
    Positive P := by
  obtain ⟨source, _, first, _, second, _, rfl⟩ :=
    (DecodedMatchingCatalogue.mem_catalogue sources targets b P).mp hP
  exact positive_fork source first second b

variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Roots] [Fintype Kind]

/-- Logical roles, compatible quotients and independent positive choices
give exactly the same occurrence condition in a legal code environment. -/
theorem weakOccurs_iff_positiveChoices
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    WeakOccurs E block G J P ↔
      ∃ Q ∈ quotients P, ∃ s ∈ admissibleChoices E block Q,
        ∃ f : Fin Q.count → Data, Realizes G J Q f s := by
  rw [weakOccurs_iff_quotient]
  constructor
  · rintro ⟨Q, hQ, hocc⟩
    exact ⟨Q, hQ, (occurs_iff_admissibleChoices E block G J Q
      (positive_quotient P Q hpositive hQ) hlegal).mp hocc⟩
  · rintro ⟨Q, hQ, hchoice⟩
    exact ⟨Q, hQ, (occurs_iff_admissibleChoices E block G J Q
      (positive_quotient P Q hpositive hQ) hlegal).mpr hchoice⟩

/-- Simultaneous deletion of actual outer and inner edges preserves the
logical-role rules in the positive fragment. -/
theorem weakFree_of_subgraph
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J H K : RGraph (Roots ⊕ Data) 3)
    (hpositive : ∀ P ∈ L, Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (hfree : WeakFree E block L H K) : WeakFree E block L G J := by
  apply (weakFree_iff_expand E block L G J).mpr
  exact DecodedPositiveCertificates.free_of_subgraph E block (expand L) G J H K
    (positive_expand L hpositive) hlegal hG hJ
    ((weakFree_iff_expand E block L H K).mp hfree)

/-- Global code legality is preserved as well as the complete logical list. -/
theorem code_legal_and_weakFree_of_subgraph
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J H K : RGraph (Roots ⊕ Data) 3)
    (hpositive : ∀ P ∈ L, Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (hfree : WeakFree E block L H K) :
    (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧ WeakFree E block L G J :=
  ⟨DecodedPositiveCertificates.code_legal_of_subgraph E G H hG hlegal,
    weakFree_of_subgraph E block L G J H K hpositive hlegal hG hJ hfree⟩

variable [Fintype Data]

/-- The proved readout invariance also preserves the interpretation allowing
compatible logical identifications; positivity is not needed for this step. -/
theorem weakFree_normalize_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) :
    WeakFree E block L (DecodedPatternOperations.normalize E block G) J ↔
      WeakFree E block L G J := by
  rw [weakFree_iff_expand, weakFree_iff_expand]
  exact DecodedPatternOperations.free_normalize E block (expand L) G J

end TuranUniversality.StructuralThree.DecodedPositiveIdentifications
