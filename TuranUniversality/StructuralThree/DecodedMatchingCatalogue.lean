module

public import TuranUniversality.StructuralThree.DecodedPatternFamilies
public import TuranUniversality.StructuralThree.DecodedMatchingRules
public import TuranUniversality.StructuralThree.RootedRandomReduction

@[expose] public section

/-! # Finite matching rules across unions of declared types

The two neighbours of a fork may have different declared types. Enumerating
all triples of one source type and two target types closes the gap between a
matching within one type pair and a matching between two unions of types.
All statements use the actual decoded relation and actual singleton codes.
Pair guards are explicit in arbitrary models and follow from reducedness on
positive support. This does not generate other machine-specific rules.
-/

namespace TuranUniversality.StructuralThree.DecodedMatchingCatalogue

open DecodedGuardedPatterns DecodedPatternFamilies

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Kind] [DecidableEq Block]

def forkAtoms (source first second : Kind) (b : Block) : Finset (Atom Kind Block 3) :=
  {.declared 0 source, .declared 1 first, .declared 2 second,
    .relation b 0 1, .relation b 0 2}

abbrev fork (source first second : Kind) (b : Block) : Pattern Kind Block where
  count := 3
  atoms := forkAtoms source first second b

theorem fork_same_target (source target : Kind) (b : Block) :
    fork source target target b = DecodedMatchingRules.matchingFork source target b := rfl

/-- An actual finite list, including both equal and different target types. -/
def catalogue (sources targets : Finset Kind) (b : Block) : Finset (Pattern Kind Block) :=
  generated ((sources ×ˢ targets) ×ˢ targets)
    (fun z => fork z.1.1 z.1.2 z.2 b)

theorem fork_mem_catalogue (sources targets : Finset Kind) (b : Block)
    {source first second : Kind} (hs : source ∈ sources)
    (ht : first ∈ targets) (hu : second ∈ targets) :
    fork source first second b ∈ catalogue sources targets b :=
  (mem_generated _ _ _).mpr ⟨((source, first), second),
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hu⟩, rfl⟩

theorem mem_catalogue (sources targets : Finset Kind) (b : Block)
    (P : Pattern Kind Block) :
    P ∈ catalogue sources targets b ↔
      ∃ source ∈ sources, ∃ first ∈ targets, ∃ second ∈ targets,
        fork source first second b = P := by
  constructor
  · intro h
    obtain ⟨⟨⟨source, first⟩, second⟩, hmem, hP⟩ := (mem_generated _ _ P).mp h
    obtain ⟨hst, hu⟩ := Finset.mem_product.mp hmem
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    exact ⟨source, hs, first, ht, second, hu, hP⟩
  · rintro ⟨source, hs, first, ht, second, hu, rfl⟩
    exact fork_mem_catalogue sources targets b hs ht hu

theorem catalogue_card_le (sources targets : Finset Kind) (b : Block) :
    (catalogue sources targets b).card ≤ sources.card * targets.card ^ 2 := by
  calc
    _ ≤ ((sources ×ˢ targets) ×ˢ targets).card := generated_card_le _ _
    _ = _ := by simp [pow_two, Nat.mul_assoc]

theorem catalogue_count (sources targets : Finset Kind) (b : Block)
    {P : Pattern Kind Block} (hP : P ∈ catalogue sources targets b) : P.count = 3 := by
  obtain ⟨source, _, first, _, second, _, rfl⟩ := (mem_catalogue sources targets b P).mp hP
  rfl

section Semantics

variable [DecidableEq Roots] [DecidableEq Data] [Fintype Kind]

theorem fork_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (source first second : Kind) (b : Block)
    (f : Fin 3 → Data) :
    (∀ A ∈ (fork source first second b).atoms, Holds E block G J f A) ↔
      GuardedRootCode.candidates E G (f 0) = {source} ∧
      GuardedRootCode.candidates E G (f 1) = {first} ∧
      GuardedRootCode.candidates E G (f 2) = {second} ∧
      Relation block G b (f 0) (f 1) ∧ Relation block G b (f 0) (f 2) := by
  change (∀ A ∈ forkAtoms source first second b, Holds E block G J f A) ↔ _
  simp only [forkAtoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]

/-- Membership in a union of declared types excludes ambiguous vertices. -/
def DeclaredIn (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (types : Finset Kind) (a : Data) : Prop :=
  ∃ k ∈ types, GuardedRootCode.candidates E G a = {k}

theorem free_catalogue_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (sources targets : Finset Kind) (b : Block) :
    Free E block (catalogue sources targets b) G J ↔
      ∀ source ∈ sources, ∀ first ∈ targets, ∀ second ∈ targets,
        ¬ Occurs E block G J (fork source first second b) := by
  constructor
  · intro h source hs first ht second hu
    exact h _ (fork_mem_catalogue sources targets b hs ht hu)
  · intro h P hP
    obtain ⟨source, hs, first, ht, second, hu, rfl⟩ :=
      (mem_catalogue sources targets b P).mp hP
    exact h source hs first ht second hu

/-- On guarded pairs, the whole target-type union has unique neighbours,
including when the two proposed neighbours have different declared types. -/
theorem right_unique
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (sources targets : Finset Kind) (b : Block)
    (hcat : catalogue sources targets b ⊆ L) (hfree : Free E block L G J)
    (a c d : Data) (ha : DeclaredIn E G sources a)
    (hc : DeclaredIn E G targets c) (hd : DeclaredIn E G targets d)
    (hac : Relation block G b a c) (had : Relation block G b a d)
    (hpair : c ≠ d → RootShadow.Adjacent G c d) : c = d := by
  by_contra hne
  obtain ⟨source, hs, hsa⟩ := ha
  obtain ⟨first, ht, htc⟩ := hc
  obtain ⟨second, hu, hud⟩ := hd
  apply hfree (fork source first second b)
    (hcat (fork_mem_catalogue sources targets b hs ht hu))
  refine ⟨![a, c, d], ?_, ?_⟩
  · exact DecodedMatchingRules.coreGuarded_three G a c d
      (DecodedMatchingRules.relation_shadow block G b hac)
      (DecodedMatchingRules.relation_shadow block G b had) (hpair hne)
  · exact (fork_atoms_iff E block G J source first second b _).mpr
      ⟨hsa, htc, hud, hac, had⟩

theorem left_unique
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (sources targets : Finset Kind) (b : Block)
    (hcat : catalogue targets sources b ⊆ L) (hfree : Free E block L G J)
    (a c d : Data) (ha : DeclaredIn E G sources a)
    (hc : DeclaredIn E G sources c) (hd : DeclaredIn E G targets d)
    (had : Relation block G b a d) (hcd : Relation block G b c d)
    (hpair : a ≠ c → RootShadow.Adjacent G a c) : a = c :=
  right_unique E block L G J targets sources b hcat hfree d a c hd ha hc
    (DecodedMatchingRules.relation_symm block G b had)
    (DecodedMatchingRules.relation_symm block G b hcd) hpair

variable [Fintype Data]

theorem right_unique_of_reduced
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (sources targets : Finset Kind) (b : Block)
    (hcat : catalogue sources targets b ⊆ L) (hfree : Free E block L G J)
    (x : Roots ⊕ Data → ℝ) (houter : RootShadow.IsOuter G)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (a c d : Data) (ha : DeclaredIn E G sources a)
    (hc : DeclaredIn E G targets c) (hd : DeclaredIn E G targets d)
    (hac : Relation block G b a c) (had : Relation block G b a d)
    (hxc : 0 < x (Sum.inr c)) (hxd : 0 < x (Sum.inr d)) : c = d :=
  right_unique E block L G J sources targets b hcat hfree a c d ha hc hd hac had
    ((RootedRandomReduction.reduced_iff_shadow G houter x).mp hred c d hxc hxd)

theorem left_unique_of_reduced
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (sources targets : Finset Kind) (b : Block)
    (hcat : catalogue targets sources b ⊆ L) (hfree : Free E block L G J)
    (x : Roots ⊕ Data → ℝ) (houter : RootShadow.IsOuter G)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (a c d : Data) (ha : DeclaredIn E G sources a)
    (hc : DeclaredIn E G sources c) (hd : DeclaredIn E G targets d)
    (had : Relation block G b a d) (hcd : Relation block G b c d)
    (hxa : 0 < x (Sum.inr a)) (hxc : 0 < x (Sum.inr c)) : a = c :=
  left_unique E block L G J sources targets b hcat hfree a c d ha hc hd had hcd
    ((RootedRandomReduction.reduced_iff_shadow G houter x).mp hred a c hxa hxc)

end Semantics

end TuranUniversality.StructuralThree.DecodedMatchingCatalogue
