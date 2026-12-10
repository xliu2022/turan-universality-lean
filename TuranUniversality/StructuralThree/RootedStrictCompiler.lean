module

public import TuranUniversality.StructuralThree.RootedGrammarCompiler

@[expose] public section

/-! # Compiling strict guarded rules without changing their semantics

The logical compiler allows compatible coincidences of source roles. The
older guarded pattern semantics instead forces every distinct core index
to have a distinct target. Adding all positional inequalities before the
logical compiler therefore recovers exactly the older semantics.

This file gives the exact finite actual-graph family for that strict
interpretation, including illegal-code patterns, with explicit finite
bounds. It also compiles the concrete heterogeneous matching catalogue
in both directions and derives its reduced positive-support consequences.
Named roots and the data sort remain fixed in these graph tests.
-/

namespace TuranUniversality.StructuralThree.RootedStrictCompiler

open DecodedGuardedPatterns DecodedIdentifications RootedPatternFamilies

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Roots] [Fintype Kind]

/-- Compile the original fully guarded interpretation by making all
positional inequalities explicit before enumerating identifications. -/
def strictFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) : Finset (Packed Roots) :=
  RootedGrammarCompiler.fullFamily E block (L.image separateAll)

omit [Fintype Roots] in
theorem weakFree_separated_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) :
    DecodedIdentificationFamilies.WeakFree E block (L.image separateAll) G J ↔
      DecodedGuardedPatterns.Free E block L G J := by
  constructor
  · intro h P hP hocc
    exact h (separateAll P) (Finset.mem_image.mpr ⟨P, hP, rfl⟩)
      ((weakOccurs_separateAll_iff E block G J P).mpr hocc)
  · intro h Q hQ hocc
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact h P hP ((weakOccurs_separateAll_iff E block G J P).mp hocc)

omit [Fintype Kind] in
theorem positive_separated (L : Finset (Pattern Kind Block))
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P) :
    ∀ Q ∈ L.image separateAll, DecodedPositiveCertificates.Positive Q := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
  exact DecodedPositiveIdentifications.positive_separateAll P (hpos P hP)

/-- The actual rooted finite family enforces both global code legality and
exactly the original strict guarded rules, with no semantic change. -/
theorem free_strictFamily_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P) :
    RootedPatternFamilies.Free (strictFamily E block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      DecodedGuardedPatterns.Free E block L G J := by
  rw [strictFamily, RootedGrammarCompiler.free_fullFamily_iff E block
    (L.image separateAll) G J hJ (positive_separated L hpos), weakFree_separated_iff]

/-- Every member is tested as a single actual source three-graph. The
remaining root-fixing and data-sort requirements are stated by UnionFree. -/
theorem unionFree_strictFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J)
    (hpos : ∀ P ∈ L, DecodedPositiveCertificates.Positive P) :
    UnionFree (strictFamily E block L) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      DecodedGuardedPatterns.Free E block L G J := by
  rw [strictFamily, RootedGrammarCompiler.unionFree_fullFamily_iff E block
    (L.image separateAll) G J hG hJ (positive_separated L hpos), weakFree_separated_iff]

theorem strictFamily_outer (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (A : Packed Roots) (hA : A ∈ strictFamily E block L) :
    RootShadow.IsOuter A.2.outer :=
  RootedGrammarCompiler.fullFamily_outer E block (L.image separateAll) A hA

/-- Explicit order bound, allowing for all source inequalities that were
added before the logical identification compiler. -/
theorem strictFamily_order_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (N M : ℕ)
    (hN : ∀ P ∈ L, P.count ≤ N) (hM : ∀ P ∈ L, P.atoms.card ≤ M)
    (A : Packed Roots) (hA : A ∈ strictFamily E block L) :
    order A ≤ Fintype.card Roots + max 1 (N + 2 * (M + N ^ 2)) := by
  apply RootedGrammarCompiler.fullFamily_order_le E block (L.image separateAll)
    N (M + N ^ 2) ?_ ?_ A hA
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact hN P hP
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact (separateAll_atoms_card_le P).trans
      (Nat.add_le_add (hM P hP) (pow_le_pow_left' (hN P hP) 2))

/-- A finite catalogue-size bound depending only on the original input
orders, atom counts, root count and the finite illegal-code catalogue. -/
theorem strictFamily_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) :
    (strictFamily E block L).card ≤
      (ActualTypeCertificates.illegalCertificates E).card +
      ∑ P ∈ L, ((P.count + 1) * P.count ^ P.count) *
        RootedGrammarCompiler.choiceBound (Fintype.card Roots) P.count
          (P.atoms.card + P.count ^ 2) := by
  apply (RootedGrammarCompiler.fullFamily_card_le E block (L.image separateAll)).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ P ∈ L, (((separateAll P).count + 1) *
        (separateAll P).count ^ (separateAll P).count) *
        RootedGrammarCompiler.choiceBound (Fintype.card Roots) (separateAll P).count
          (separateAll P).atoms.card :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro P _
      exact Nat.mul_le_mul_left _ (RootedGrammarCompiler.choiceBound_mono _
        (Nat.le_refl P.count) (separateAll_atoms_card_le P))

/-- Both orientations of heterogeneous forks are needed for a matching
between two unions of declared types. -/
def matchingRules (sources targets : Finset Kind) (b : Block) : Finset (Pattern Kind Block) :=
  DecodedMatchingCatalogue.catalogue sources targets b ∪
    DecodedMatchingCatalogue.catalogue targets sources b

omit [Fintype Kind] in
theorem matchingRules_positive (sources targets : Finset Kind) (b : Block) :
    ∀ P ∈ matchingRules sources targets b, DecodedPositiveCertificates.Positive P := by
  intro P hP
  rcases Finset.mem_union.mp hP with hP | hP
  · exact DecodedPositiveIdentifications.positive_catalogue sources targets b P hP
  · exact DecodedPositiveIdentifications.positive_catalogue targets sources b P hP

/-- The actual finite rooted forbidden family for both matching directions,
including every bounded pattern excluding globally illegal codes. -/
def matchingFamily (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (sources targets : Finset Kind) (b : Block) : Finset (Packed Roots) :=
  strictFamily E block (matchingRules sources targets b)

theorem unionFree_matchingFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (sources targets : Finset Kind) (b : Block)
    (G J : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G)
    (hJ : RootedPositivePatterns.DataOnly J) :
    UnionFree (matchingFamily E block sources targets b) G J ↔
      (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧
      DecodedGuardedPatterns.Free E block (matchingRules sources targets b) G J :=
  unionFree_strictFamily_iff E block _ G J hG hJ (matchingRules_positive sources targets b)

variable [Fintype Data]

/-- Avoiding the actual compiled family, followed by finite reduction,
forces unique positive neighbours across the entire target-type union. -/
theorem matching_right_unique_of_unionFree
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (sources targets : Finset Kind) (b : Block)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J)
    (hfree : UnionFree (matchingFamily E block sources targets b) G J)
    (x : Roots ⊕ Data → ℝ)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (a c d : Data) (ha : DecodedMatchingCatalogue.DeclaredIn E G sources a)
    (hc : DecodedMatchingCatalogue.DeclaredIn E G targets c)
    (hd : DecodedMatchingCatalogue.DeclaredIn E G targets d)
    (hac : Relation block G b a c) (had : Relation block G b a d)
    (hxc : 0 < x (Sum.inr c)) (hxd : 0 < x (Sum.inr d)) : c = d := by
  have hrules := ((unionFree_matchingFamily_iff E block sources targets b G J hG hJ).mp hfree).2
  exact DecodedMatchingCatalogue.right_unique_of_reduced E block
    (matchingRules sources targets b) G J sources targets b Finset.subset_union_left hrules
    x hG hred a c d ha hc hd hac had hxc hxd

/-- The reversed fork catalogue likewise forces unique positive sources;
neither semantic rule avoidance nor code legality is separately assumed. -/
theorem matching_left_unique_of_unionFree
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (sources targets : Finset Kind) (b : Block)
    (hG : RootShadow.IsOuter G) (hJ : RootedPositivePatterns.DataOnly J)
    (hfree : UnionFree (matchingFamily E block sources targets b) G J)
    (x : Roots ⊕ Data → ℝ)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (a c d : Data) (ha : DecodedMatchingCatalogue.DeclaredIn E G sources a)
    (hc : DecodedMatchingCatalogue.DeclaredIn E G sources c)
    (hd : DecodedMatchingCatalogue.DeclaredIn E G targets d)
    (had : Relation block G b a d) (hcd : Relation block G b c d)
    (hxa : 0 < x (Sum.inr a)) (hxc : 0 < x (Sum.inr c)) : a = c := by
  have hrules := ((unionFree_matchingFamily_iff E block sources targets b G J hG hJ).mp hfree).2
  exact DecodedMatchingCatalogue.left_unique_of_reduced E block
    (matchingRules sources targets b) G J sources targets b Finset.subset_union_right hrules
    x hG hred a c d ha hc hd had hcd hxa hxc

end TuranUniversality.StructuralThree.RootedStrictCompiler
