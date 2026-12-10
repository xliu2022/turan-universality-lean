module

public import TuranUniversality.StructuralThree.DecodedRootedCompiler
public import TuranUniversality.StructuralThree.DecodedPositiveIdentifications
public import TuranUniversality.StructuralThree.RootedIllegalCodes

@[expose] public section

/-! # A finite rooted graph compiler for positive logical rule lists

Compatible position identifications, independent root choices, bounded type
certificates and private inner partners are now composed. The output is an
actual finite family with varying source orders. Illegal-code patterns are
included, so avoiding the full family supplies global code legality rather
than assuming it as an extra hypothesis of the final equivalence.

With an outer/data-only target presentation, each test uses one actual
three-graph. Its homomorphisms still fix the named roots and send data to
data. This is not unrestricted unlabelled compilation. The input machine
rule list and the separate inner forbidden-pattern condition remain inputs.
-/

namespace TuranUniversality.StructuralThree.RootedGrammarCompiler

open DecodedGuardedPatterns RootedPatternFamilies

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Roots] [Fintype Kind]

/-- Compile a fully guarded pattern and retain its core size as a tag. -/
def fixedFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) : Finset (Packed Roots) :=
  (DecodedRootedCompiler.family E block P).image pack

/-- Compile every compatible identified core of an original logical rule. -/
def identifiedFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) : Finset (Packed Roots) :=
  (DecodedIdentificationFamilies.quotients P).biUnion (fixedFamily E block)

/-- The actual compiled finite rule catalogue, before global code checks. -/
def ruleFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (Packed Roots) :=
  L.biUnion (identifiedFamily E block)

/-- Add the finite actual graphs excluding empty candidate codes. -/
def fullFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (Packed Roots) :=
  RootedIllegalCodes.family E ∪ ruleFamily E block L

theorem occurs_iff_fixedFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (P : Pattern Kind Block) (hpos : DecodedPositiveCertificates.Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    Occurs E block G J P ↔ ∃ A ∈ fixedFamily E block P, RootedPatternFamilies.Realizes A G J := by
  rw [DecodedRootedCompiler.occurs_iff_family E block G J hJ P hpos hlegal]
  constructor
  · rintro ⟨A, hA, hreal⟩
    exact ⟨pack A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hreal⟩
  · rintro ⟨A, hA, hreal⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨B, hB, hreal⟩

/-- Every logical witness, including all compatible role coincidences,
is exactly a rooted homomorphism of one explicitly compiled finite graph. -/
theorem weakOccurs_iff_identifiedFamily
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (P : Pattern Kind Block) (hpos : DecodedPositiveCertificates.Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    DecodedIdentifications.WeakOccurs E block G J P ↔
      ∃ A ∈ identifiedFamily E block P, RootedPatternFamilies.Realizes A G J := by
  rw [DecodedIdentificationFamilies.weakOccurs_iff_quotient]
  constructor
  · rintro ⟨Q, hQ, hocc⟩
    obtain ⟨A, hA, hreal⟩ := (occurs_iff_fixedFamily E block G J hJ Q
      (DecodedPositiveIdentifications.positive_quotient P Q hpos hQ) hlegal).mp hocc
    exact ⟨A, Finset.mem_biUnion.mpr ⟨Q, hQ, hA⟩, hreal⟩
  · rintro ⟨A, hA, hreal⟩
    obtain ⟨Q, hQ, hQA⟩ := Finset.mem_biUnion.mp hA
    exact ⟨Q, hQ, (occurs_iff_fixedFamily E block G J hJ Q
      (DecodedPositiveIdentifications.positive_quotient P Q hpos hQ) hlegal).mpr
      ⟨A, hQA, hreal⟩⟩

theorem free_ruleFamily_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    RootedPatternFamilies.Free (ruleFamily E block L) G J ↔
      DecodedIdentificationFamilies.WeakFree E block L G J := by
  constructor
  · intro h P hP hocc
    obtain ⟨A, hA, hreal⟩ :=
      (weakOccurs_iff_identifiedFamily E block G J hJ P (hpos P hP) hlegal).mp hocc
    exact h A (Finset.mem_biUnion.mpr ⟨P, hP, hA⟩) hreal
  · intro h A hA hreal
    obtain ⟨P, hP, hPA⟩ := Finset.mem_biUnion.mp hA
    exact h P hP
      ((weakOccurs_iff_identifiedFamily E block G J hJ P (hpos P hP) hlegal).mpr
        ⟨A, hPA, hreal⟩)

/-- Global code legality is enforced by members of the output family. -/
theorem free_fullFamily_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P) :
    RootedPatternFamilies.Free (fullFamily E block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      DecodedIdentificationFamilies.WeakFree E block L G J := by
  rw [fullFamily, RootedPatternFamilies.free_union, RootedIllegalCodes.free_iff_code_legal E G J hJ]
  constructor
  · rintro ⟨hc, hf⟩
    exact ⟨hc, (free_ruleFamily_iff E block L G J hJ hpos hc).mp hf⟩
  · rintro ⟨hc, hf⟩
    exact ⟨hc, (free_ruleFamily_iff E block L G J hJ hpos hc).mpr hf⟩

theorem fixedFamily_outer (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) (A : Packed Roots) (hA : A ∈ fixedFamily E block P) :
    RootShadow.IsOuter A.2.outer := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  exact DecodedRootedCompiler.family_outer_isOuter E block P hB

theorem identifiedFamily_outer (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) (A : Packed Roots) (hA : A ∈ identifiedFamily E block P) :
    RootShadow.IsOuter A.2.outer := by
  obtain ⟨Q, _, hQ⟩ := Finset.mem_biUnion.mp hA
  exact fixedFamily_outer E block Q A hQ

theorem ruleFamily_outer (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (A : Packed Roots) (hA : A ∈ ruleFamily E block L) :
    RootShadow.IsOuter A.2.outer := by
  obtain ⟨P, _, hP⟩ := Finset.mem_biUnion.mp hA
  exact identifiedFamily_outer E block P A hP

theorem fullFamily_outer (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (A : Packed Roots) (hA : A ∈ fullFamily E block L) :
    RootShadow.IsOuter A.2.outer := by
  rcases Finset.mem_union.mp hA with hA | hA
  · exact RootedIllegalCodes.family_outer_isOuter E A hA
  · exact ruleFamily_outer E block L A hA

/-- The final catalogue consists of single actual three-graph tests.
Only named-root fixing and the data sort remain in the homomorphisms. -/
theorem unionFree_fullFamily_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P) :
    UnionFree (fullFamily E block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      DecodedIdentificationFamilies.WeakFree E block L G J :=
  (unionFree_iff_free _ G J (fullFamily_outer E block L) hG hJ).trans
    (free_fullFamily_iff E block L G J hJ hpos)

theorem fixedFamily_order_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) (A : Packed Roots) (hA : A ∈ fixedFamily E block P) :
    order A ≤ Fintype.card Roots + P.count + 2 * P.atoms.card := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  rw [order_eq_vertex_card]
  exact DecodedRootedCompiler.family_vertex_card_le E block P hB

theorem identifiedFamily_order_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) (A : Packed Roots) (hA : A ∈ identifiedFamily E block P) :
    order A ≤ Fintype.card Roots + P.count + 2 * P.atoms.card := by
  obtain ⟨Q, hQ, hQA⟩ := Finset.mem_biUnion.mp hA
  have hn := DecodedIdentificationFamilies.quotient_count_le P Q hQ
  have ha := DecodedIdentificationFamilies.quotient_atoms_card_le P Q hQ
  exact (fixedFamily_order_le E block Q A hQA).trans
    (Nat.add_le_add (Nat.add_le_add_left hn _) (Nat.mul_le_mul_left 2 ha))

/-- One bound covers both rule patterns and the one-position illegal-code patterns. -/
theorem fullFamily_order_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ P ∈ L, P.count ≤ N) (hM : ∀ P ∈ L, P.atoms.card ≤ M)
    (A : Packed Roots) (hA : A ∈ fullFamily E block L) :
    order A ≤ Fintype.card Roots + max 1 (N + 2 * M) := by
  rcases Finset.mem_union.mp hA with hA | hA
  · rw [RootedIllegalCodes.family_order E A hA]
    exact Nat.add_le_add_left (le_max_left _ _) _
  · obtain ⟨P, hP, hPA⟩ := Finset.mem_biUnion.mp hA
    have h := identifiedFamily_order_le E block P A hPA
    have hn := hN P hP
    have hm := hM P hP
    have hmax := le_max_right 1 (N + 2 * M)
    omega

/-- The explicit certificate-choice bound used for the whole finite family. -/
def choiceBound (q n a : ℕ) : ℕ :=
  (max 1 q) ^ (n ^ 2 + a) * (2 ^ q.choose 2) ^ a

theorem choiceBound_mono (q : ℕ) {n n' a a' : ℕ} (hn : n ≤ n') (ha : a ≤ a') :
    choiceBound q n a ≤ choiceBound q n' a' := by
  apply Nat.mul_le_mul
  · exact pow_le_pow_right' (le_max_left _ _)
      (Nat.add_le_add (pow_le_pow_left' hn 2) ha)
  · exact pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr (by positivity)) ha

theorem fixedFamily_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) :
    (fixedFamily E block P).card ≤ choiceBound (Fintype.card Roots) P.count P.atoms.card :=
  Finset.card_image_le.trans ((DecodedRootedCompiler.family_card_le E block P).trans
    (DecodedPositiveCertificates.choices_card_le E P))

theorem identifiedFamily_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) :
    (identifiedFamily E block P).card ≤
      ((P.count + 1) * P.count ^ P.count) *
        choiceBound (Fintype.card Roots) P.count P.atoms.card := by
  calc
    _ ≤ ∑ Q ∈ DecodedIdentificationFamilies.quotients P, (fixedFamily E block Q).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ DecodedIdentificationFamilies.quotients P,
        choiceBound (Fintype.card Roots) P.count P.atoms.card := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact (fixedFamily_card_le E block Q).trans
        (choiceBound_mono _ (DecodedIdentificationFamilies.quotient_count_le P Q hQ)
          (DecodedIdentificationFamilies.quotient_atoms_card_le P Q hQ))
    _ = (DecodedIdentificationFamilies.quotients P).card *
        choiceBound (Fintype.card Roots) P.count P.atoms.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (DecodedIdentificationFamilies.quotients_card_le P)

theorem ruleFamily_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    (ruleFamily E block L).card ≤ ∑ P ∈ L,
      ((P.count + 1) * P.count ^ P.count) *
        choiceBound (Fintype.card Roots) P.count P.atoms.card := by
  exact Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun P _ => identifiedFamily_card_le E block P))

theorem fullFamily_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    (fullFamily E block L).card ≤
      (ActualTypeCertificates.illegalCertificates E).card +
      ∑ P ∈ L, ((P.count + 1) * P.count ^ P.count) *
        choiceBound (Fintype.card Roots) P.count P.atoms.card := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (RootedIllegalCodes.family_card_le E) (ruleFamily_card_le E block L))

end TuranUniversality.StructuralThree.RootedGrammarCompiler
