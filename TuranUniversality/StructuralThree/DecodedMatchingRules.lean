module

public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-! # Concrete guarded matching-fork and single-anchor rules

The three-position fork and four-position phase rule are explicit finite
patterns in the actual decoded language. Their occurrence conditions below
use actual candidate codes, root-block edges, distinct data vertices and all
core pair guards. No unguarded degree or anchor bound is inferred.

These are concrete rule instances, not a compilation of the whole causal
grammar into ordinary unlabelled forbidden hypergraphs.
-/

namespace TuranUniversality.StructuralThree.DecodedMatchingRules

open DecodedGuardedPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Kind]

/-- The five concrete atoms, with their fixed three-position type. -/
def matchingForkAtoms (source target : Kind) (b : Block) : Finset (Atom Kind Block 3) :=
  {.declared 0 source, .declared 1 target, .declared 2 target,
    .relation b 0 1, .relation b 0 2}

/-- Two distinct neighbours of a declared source in one declared target type. -/
abbrev matchingFork (source target : Kind) (b : Block) : Pattern Kind Block where
  count := 3
  atoms := matchingForkAtoms source target b

/-- The six concrete atoms, with their fixed four-position type. -/
def singleAnchorAtoms (payload phase : Kind) (b : Block) : Finset (Atom Kind Block 4) :=
  {.declared 0 payload, .declared 1 phase,
    .declared 2 payload, .declared 3 phase, .relation b 0 1, .relation b 2 3}

/-- Two disjoint phase-matching edges with payload endpoints: the
four-position single-anchor obstruction. -/
abbrev singleAnchor (payload phase : Kind) (b : Block) : Pattern Kind Block where
  count := 4
  atoms := singleAnchorAtoms payload phase b

theorem matchingFork_atoms_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (source target : Kind) (b : Block)
    (f : Fin 3 → Data) :
    (∀ A ∈ (matchingFork source target b).atoms, Holds E block G J f A) ↔
      GuardedRootCode.candidates E G (f 0) = {source} ∧
      GuardedRootCode.candidates E G (f 1) = {target} ∧
      GuardedRootCode.candidates E G (f 2) = {target} ∧
      Relation block G b (f 0) (f 1) ∧ Relation block G b (f 0) (f 2) := by
  change (∀ A ∈ matchingForkAtoms source target b, Holds E block G J f A) ↔ _
  simp only [matchingForkAtoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]

theorem singleAnchor_atoms_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (payload phase : Kind) (b : Block)
    (f : Fin 4 → Data) :
    (∀ A ∈ (singleAnchor payload phase b).atoms, Holds E block G J f A) ↔
      GuardedRootCode.candidates E G (f 0) = {payload} ∧
      GuardedRootCode.candidates E G (f 1) = {phase} ∧
      GuardedRootCode.candidates E G (f 2) = {payload} ∧
      GuardedRootCode.candidates E G (f 3) = {phase} ∧
      Relation block G b (f 0) (f 1) ∧ Relation block G b (f 2) (f 3) := by
  change (∀ A ∈ singleAnchorAtoms payload phase b, Holds E block G J f A) ↔ _
  simp only [singleAnchorAtoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]

/-- An actual three-vertex fork with every pair guarded. -/
def ForkConfiguration
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (source target : Kind) (b : Block)
    (a c d : Data) : Prop :=
  Function.Injective (![a, c, d] : Fin 3 → Data) ∧
  CoreGuarded G (![a, c, d] : Fin 3 → Data) ∧
  GuardedRootCode.candidates E G a = {source} ∧
  GuardedRootCode.candidates E G c = {target} ∧
  GuardedRootCode.candidates E G d = {target} ∧
  Relation block G b a c ∧ Relation block G b a d

/-- The actual four phase positions, with all six pair guards. -/
def AnchorConfiguration
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (payload phase : Kind) (b : Block)
    (p c q d : Data) : Prop :=
  Function.Injective (![p, c, q, d] : Fin 4 → Data) ∧
  CoreGuarded G (![p, c, q, d] : Fin 4 → Data) ∧
  GuardedRootCode.candidates E G p = {payload} ∧
  GuardedRootCode.candidates E G c = {phase} ∧
  GuardedRootCode.candidates E G q = {payload} ∧
  GuardedRootCode.candidates E G d = {phase} ∧
  Relation block G b p c ∧ Relation block G b q d

/-- Exact matching-fork interpretation; distinctness follows from the
source pattern's pair guards, rather than an added occurrence hypothesis. -/
theorem occurs_matchingFork_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (source target : Kind) (b : Block) :
    Occurs E block G J (matchingFork source target b) ↔
      ∃ a c d, ForkConfiguration E block G source target b a c d := by
  change (∃ f : Fin 3 → Data, CoreGuarded G f ∧
    ∀ A ∈ (matchingFork source target b).atoms, Holds E block G J f A) ↔ _
  constructor
  · rintro ⟨f, hguard, hatoms⟩
    have hvec : (![f 0, f 1, f 2] : Fin 3 → Data) = f := by
      funext i
      fin_cases i <;> rfl
    refine ⟨f 0, f 1, f 2, ?_⟩
    unfold ForkConfiguration
    rw [hvec]
    exact ⟨hguard.injective G f, hguard,
      (matchingFork_atoms_iff E block G J source target b f).mp hatoms⟩
  · rintro ⟨a, c, d, _, hguard, hs, hc, hd, hac, had⟩
    refine ⟨![a, c, d], hguard, ?_⟩
    apply (matchingFork_atoms_iff E block G J source target b _).mpr
    exact ⟨hs, hc, hd, hac, had⟩

/-- Exact interpretation of the four-position phase single-anchor rule. -/
theorem occurs_singleAnchor_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (payload phase : Kind) (b : Block) :
    Occurs E block G J (singleAnchor payload phase b) ↔
      ∃ p c q d, AnchorConfiguration E block G payload phase b p c q d := by
  change (∃ f : Fin 4 → Data, CoreGuarded G f ∧
    ∀ A ∈ (singleAnchor payload phase b).atoms, Holds E block G J f A) ↔ _
  constructor
  · rintro ⟨f, hguard, hatoms⟩
    have hvec : (![f 0, f 1, f 2, f 3] : Fin 4 → Data) = f := by
      funext i
      fin_cases i <;> rfl
    refine ⟨f 0, f 1, f 2, f 3, ?_⟩
    unfold AnchorConfiguration
    rw [hvec]
    exact ⟨hguard.injective G f, hguard,
      (singleAnchor_atoms_iff E block G J payload phase b f).mp hatoms⟩
  · rintro ⟨p, c, q, d, _, hguard, hp, hc, hq, hd, hpc, hqd⟩
    refine ⟨![p, c, q, d], hguard, ?_⟩
    apply (singleAnchor_atoms_iff E block G J payload phase b _).mpr
    exact ⟨hp, hc, hq, hd, hpc, hqd⟩

theorem no_matchingFork_of_free
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (source target : Kind) (b : Block)
    (hmem : matchingFork source target b ∈ L) (hfree : Free E block L G J) :
    ¬ ∃ a c d, ForkConfiguration E block G source target b a c d := by
  intro h
  exact hfree _ hmem ((occurs_matchingFork_iff E block G J source target b).mpr h)

theorem no_singleAnchor_of_free
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (payload phase : Kind) (b : Block)
    (hmem : singleAnchor payload phase b ∈ L) (hfree : Free E block L G J) :
    ¬ ∃ p c q d, AnchorConfiguration E block G payload phase b p c q d := by
  intro h
  exact hfree _ hmem ((occurs_singleAnchor_iff E block G J payload phase b).mpr h)

omit [DecidableEq Block] in
/-- A decoded relation incidence supplies its own root-shadow guard. -/
theorem relation_shadow (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) {a c : Data} (h : Relation block G b a c) : RootShadow.Adjacent G a c := by
  obtain ⟨i, _, he⟩ := h
  exact ⟨i, he⟩

omit [DecidableEq Block] in
theorem relation_symm (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) {a c : Data} (h : Relation block G b a c) : Relation block G b c a := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, ?_⟩
  have hs : ({Sum.inl i, Sum.inr c, Sum.inr a} : Finset (Roots ⊕ Data)) =
      {Sum.inl i, Sum.inr a, Sum.inr c} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact hs.symm ▸ he

theorem coreGuarded_three (G : RGraph (Roots ⊕ Data) 3) (a c d : Data)
    (hac : RootShadow.Adjacent G a c) (had : RootShadow.Adjacent G a d)
    (hcd : RootShadow.Adjacent G c d) : CoreGuarded G (![a, c, d] : Fin 3 → Data) := by
  have hca := RootShadow.adjacent_symm G hac
  have hda := RootShadow.adjacent_symm G had
  have hdc := RootShadow.adjacent_symm G hcd
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Within a declared type pair, a source has at most one neighbour whenever
two different candidate neighbours would be root-shadow adjacent. -/
theorem matching_right_unique
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (source target : Kind) (b : Block)
    (hmem : matchingFork source target b ∈ L) (hfree : Free E block L G J)
    (a c d : Data)
    (hs : GuardedRootCode.candidates E G a = {source})
    (hc : GuardedRootCode.candidates E G c = {target})
    (hd : GuardedRootCode.candidates E G d = {target})
    (hac : Relation block G b a c) (had : Relation block G b a d)
    (hpair : c ≠ d → RootShadow.Adjacent G c d) : c = d := by
  by_contra hne
  have hguard := coreGuarded_three G a c d
    (relation_shadow block G b hac) (relation_shadow block G b had) (hpair hne)
  exact no_matchingFork_of_free E block L G J source target b hmem hfree
    ⟨a, c, d, hguard.injective G _, hguard, hs, hc, hd, hac, had⟩

/-- The reversed typed fork gives the analogous unique-source statement. -/
theorem matching_left_unique
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (source target : Kind) (b : Block)
    (hmem : matchingFork target source b ∈ L) (hfree : Free E block L G J)
    (a c d : Data)
    (ha : GuardedRootCode.candidates E G a = {source})
    (hc : GuardedRootCode.candidates E G c = {source})
    (hd : GuardedRootCode.candidates E G d = {target})
    (had : Relation block G b a d) (hcd : Relation block G b c d)
    (hpair : a ≠ c → RootShadow.Adjacent G a c) : a = c :=
  matching_right_unique E block L G J target source b hmem hfree d a c
    hd ha hc (relation_symm block G b had) (relation_symm block G b hcd) hpair

/-- Different actual singleton declarations cannot describe the same vertex. -/
theorem declared_ne
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (k l : Kind) (hkl : k ≠ l) (a c : Data)
    (ha : GuardedRootCode.candidates E G a = {k})
    (hc : GuardedRootCode.candidates E G c = {l}) : a ≠ c := by
  intro hac
  apply hkl
  apply Finset.singleton_inj.mp
  exact ha.symm.trans ((congrArg (GuardedRootCode.candidates E G) hac).trans hc)

/-- On a shadow-pair-covered set, the two matching-fork rules and the
four-position phase rule permit at most one payload--phase edge. The shadow
coverage premise is explicit; this is not an unguarded global anchor claim. -/
theorem anchor_pair_unique
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3)
    (payload phase : Kind) (b : Block) (hkind : payload ≠ phase)
    (hsource : matchingFork payload phase b ∈ L)
    (htarget : matchingFork phase payload b ∈ L)
    (hanchor : singleAnchor payload phase b ∈ L) (hfree : Free E block L G J)
    (p c q d : Data)
    (hp : GuardedRootCode.candidates E G p = {payload})
    (hc : GuardedRootCode.candidates E G c = {phase})
    (hq : GuardedRootCode.candidates E G q = {payload})
    (hd : GuardedRootCode.candidates E G d = {phase})
    (hpc : Relation block G b p c) (hqd : Relation block G b q d)
    (hcover : ∀ a ∈ ({p, c, q, d} : Finset Data),
      ∀ a' ∈ ({p, c, q, d} : Finset Data), a ≠ a' → RootShadow.Adjacent G a a') :
    p = q ∧ c = d := by
  have hpq : p = q := by
    by_contra hpq
    have hcd : c ≠ d := by
      intro hcd
      subst d
      exact hpq (matching_left_unique E block L G J payload phase b htarget hfree
        p q c hp hq hc hpc hqd (fun hne => hcover p (by simp) q (by simp) hne))
    have hpcne := declared_ne E G payload phase hkind p c hp hc
    have hpdne := declared_ne E G payload phase hkind p d hp hd
    have hqcne := declared_ne E G payload phase hkind q c hq hc
    have hqdne := declared_ne E G payload phase hkind q d hq hd
    have hinj : Function.Injective (![p, c, q, d] : Fin 4 → Data) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hguard : CoreGuarded G (![p, c, q, d] : Fin 4 → Data) := by
      intro i j hij
      apply hcover _ _ _ _ (hinj.ne hij)
      · fin_cases i <;> simp
      · fin_cases j <;> simp
    exact no_singleAnchor_of_free E block L G J payload phase b hanchor hfree
      ⟨p, c, q, d, hinj, hguard, hp, hc, hq, hd, hpc, hqd⟩
  refine ⟨hpq, ?_⟩
  subst q
  exact matching_right_unique E block L G J payload phase b hsource hfree
    p c d hp hc hd hpc hqd (fun hne => hcover c (by simp) d (by simp) hne)

end TuranUniversality.StructuralThree.DecodedMatchingRules
