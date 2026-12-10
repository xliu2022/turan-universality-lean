module

public import TuranUniversality.StructuralThree.ActualCodeCompletion

@[expose] public section

/-! # Finite present-edge certificates for actual declared types

A certificate is a finite collection of two-root incidences at one actual
data vertex. All certificates are enumerated inside the finite universe of
root pairs. Empty candidate sets are exactly witnessed by certificates of
size at most the number of types. Once those illegal certificates are absent,
a singleton declaration is exactly witnessed by a certificate of size at most
one less than the number of types.

Only certificate realization is a present-edge condition. The nonempty-code
premise for recognizing a declaration is explicit and can be obtained from
the separate finite illegal-certificate family. Arbitrary candidate atoms
are not asserted to be present-edge conditions.
-/

namespace TuranUniversality.StructuralThree.ActualTypeCertificates

open Weighted

universe u v w
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

/-- Every incidence in the certificate is an actual edge at the named data point. -/
def Realized (G : RGraph (Roots ⊕ Data) 3) (a : Data) (I : Finset (Finset Roots)) : Prop :=
  I ⊆ (RootedModel.ofRGraph G).rootLink a

theorem realized_iff_edges (G : RGraph (Roots ⊕ Data) 3) (a : Data)
    (I : Finset (Finset Roots)) :
    Realized G a I ↔ ∀ p ∈ I, p.disjSum ({a} : Finset Data) ∈ G.edges := by
  simp only [Realized, Finset.subset_iff, RootedModel.mem_rootLink,
    ActualRootedLinks.mem_ofRGraph]

/-- Realization is monotone under actual edge addition, with no type or
weight assumption. This is the positive nature of the certificate itself. -/
theorem Realized.mono (G H : RGraph (Roots ⊕ Data) 3) (a : Data)
    (I : Finset (Finset Roots)) (hGH : G.edges ⊆ H.edges) (h : Realized G a I) :
    Realized H a I := by
  apply (realized_iff_edges H a I).mpr
  intro p hp
  exact hGH ((realized_iff_edges G a I).mp h p hp)

variable [Fintype Roots]

/-- The certificate is precisely a finite collection of literal two-root triples. -/
theorem realized_iff_twoRoot_edges (G : RGraph (Roots ⊕ Data) 3) (a : Data)
    (I : Finset (Finset Roots)) (hI : I ⊆ Finset.univ.powersetCard 2) :
    Realized G a I ↔ ∀ i j : Roots, i ≠ j → {i, j} ∈ I →
      ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  constructor
  · intro h i j hij hp
    exact (ActualRootedLinks.rootPair_mem G i j a).mp (h hp)
  · intro h p hp
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp
      ((Finset.mem_powersetCard.mp (hI hp)).2)
    exact (ActualRootedLinks.rootPair_mem G i j a).mpr (h i j hij hp)

variable {Kind : Type w} [Fintype Kind] [DecidableEq Kind]

/-- Enumerate every bounded certificate for one singleton declaration. -/
def declarationCertificates (E : Kind → Finset (Finset Roots)) (k : Kind) :
    Finset (Finset (Finset Roots)) :=
  (Finset.univ.powersetCard 2).powerset.filter fun I =>
    I.card ≤ Fintype.card Kind - 1 ∧ CodeCandidates.candidates E I = {k}

/-- Enumerate every bounded certificate for an illegal, empty candidate set. -/
def illegalCertificates (E : Kind → Finset (Finset Roots)) :
    Finset (Finset (Finset Roots)) :=
  (Finset.univ.powersetCard 2).powerset.filter fun I =>
    I.card ≤ Fintype.card Kind ∧ CodeCandidates.candidates E I = ∅

@[simp] theorem mem_declarationCertificates (E : Kind → Finset (Finset Roots))
    (k : Kind) (I : Finset (Finset Roots)) :
    I ∈ declarationCertificates E k ↔ I ⊆ Finset.univ.powersetCard 2 ∧
      I.card ≤ Fintype.card Kind - 1 ∧ CodeCandidates.candidates E I = {k} := by
  simp [declarationCertificates]

@[simp] theorem mem_illegalCertificates (E : Kind → Finset (Finset Roots))
    (I : Finset (Finset Roots)) :
    I ∈ illegalCertificates E ↔ I ⊆ Finset.univ.powersetCard 2 ∧
      I.card ≤ Fintype.card Kind ∧ CodeCandidates.candidates E I = ∅ := by
  simp [illegalCertificates]

/-- The actual singleton declaration has a bounded realized certificate. -/
theorem exists_declarationCertificate
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (a : Data) (k : Kind) (h : GuardedRootCode.candidates E G a = {k}) :
    ∃ I ∈ declarationCertificates E k, Realized G a I := by
  have hc : CodeCandidates.candidates E ((RootedModel.ofRGraph G).rootLink a) = {k} := by
    rw [ActualCodeCompletion.candidates_bridge]
    exact h
  obtain ⟨I, hI, hcard, hcode⟩ :=
    CodeCandidates.exists_declaration_certificate E ((RootedModel.ofRGraph G).rootLink a) k hc
  exact ⟨I, (mem_declarationCertificates E k I).mpr
    ⟨hI.trans (CodeCandidates.rootLink_subset_pairs _ a), hcard, hcode⟩, hI⟩

/-- With a legal nonempty code, a positive declaration certificate is
equivalent to the complete actual candidate set being that singleton. -/
theorem declared_iff_certificate
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (a : Data) (k : Kind) (hlegal : (GuardedRootCode.candidates E G a).Nonempty) :
    GuardedRootCode.candidates E G a = {k} ↔
      ∃ I ∈ declarationCertificates E k, Realized G a I := by
  constructor
  · exact exists_declarationCertificate E G a k
  · rintro ⟨I, hI, hreal⟩
    have hcode := ((mem_declarationCertificates E k I).mp hI).2.2
    have hnonempty :
        (CodeCandidates.candidates E ((RootedModel.ofRGraph G).rootLink a)).Nonempty := by
      rw [ActualCodeCompletion.candidates_bridge]
      exact hlegal
    rw [← ActualCodeCompletion.candidates_bridge]
    exact CodeCandidates.declaration_persists E k hcode hreal hnonempty

/-- Illegal actual codes are exactly those containing a bounded positive
illegal-code certificate. No nonempty-code premise is used here. -/
theorem illegal_iff_certificate
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    GuardedRootCode.candidates E G a = ∅ ↔
      ∃ I ∈ illegalCertificates E, Realized G a I := by
  constructor
  · intro h
    have hc : CodeCandidates.candidates E ((RootedModel.ofRGraph G).rootLink a) = ∅ := by
      rw [ActualCodeCompletion.candidates_bridge]
      exact h
    obtain ⟨I, hI, hcard, hcode⟩ :=
      CodeCandidates.exists_illegal_certificate E ((RootedModel.ofRGraph G).rootLink a) hc
    exact ⟨I, (mem_illegalCertificates E I).mpr
      ⟨hI.trans (CodeCandidates.rootLink_subset_pairs _ a), hcard, hcode⟩, hI⟩
  · rintro ⟨I, hI, hreal⟩
    rw [← ActualCodeCompletion.candidates_bridge]
    exact CodeCandidates.illegality_persists E
      (((mem_illegalCertificates E I).mp hI).2.2) hreal

/-- The ambient nonempty-code condition is exactly avoidance of the
explicit finite positive illegal-certificate family. -/
theorem nonempty_iff_no_illegal_certificate
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    (GuardedRootCode.candidates E G a).Nonempty ↔
      ¬ ∃ I ∈ illegalCertificates E, Realized G a I := by
  rw [Finset.nonempty_iff_ne_empty]
  exact not_congr (illegal_iff_certificate E G a)

/-- Declaration recognition with code legality supplied by the actual
absence of its finite illegal present-edge certificates. -/
theorem declared_iff_certificate_of_no_illegal
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (a : Data) (k : Kind)
    (hlegal : ¬ ∃ I ∈ illegalCertificates E, Realized G a I) :
    GuardedRootCode.candidates E G a = {k} ↔
      ∃ I ∈ declarationCertificates E k, Realized G a I :=
  declared_iff_certificate E G a k
    ((nonempty_iff_no_illegal_certificate E G a).mpr hlegal)

/-- Every declaration certificate uses at most one incidence per excluded type. -/
theorem declarationCertificate_card_le (E : Kind → Finset (Finset Roots)) (k : Kind)
    {I : Finset (Finset Roots)} (hI : I ∈ declarationCertificates E k) :
    I.card ≤ Fintype.card Kind - 1 :=
  ((mem_declarationCertificates E k I).mp hI).2.1

theorem illegalCertificate_card_le (E : Kind → Finset (Finset Roots))
    {I : Finset (Finset Roots)} (hI : I ∈ illegalCertificates E) :
    I.card ≤ Fintype.card Kind :=
  ((mem_illegalCertificates E I).mp hI).2.1

end TuranUniversality.StructuralThree.ActualTypeCertificates
