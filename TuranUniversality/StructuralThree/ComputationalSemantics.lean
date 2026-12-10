module

public import TuranUniversality.StructuralThree.ComputationalGrammar

@[expose] public section

/-! # Exact semantics of the physical computational catalogue

Avoiding the explicit finite list is equivalent to the ten guarded
capacities, the actual permitted state copies, forward and reverse
coherence, and absence of a time incidence between the two leaves of a
common star. Every declaration is a singleton actual candidate code.
Coherence permits its master roles to coincide. No unguarded matching law
is asserted on an arbitrary graph.
-/

namespace TuranUniversality.StructuralThree.ComputationalSemantics

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedMatchingRules ComputationalGrammar

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Kind]

/-- All logical positions carry their actual declared type. -/
def Declarations {n : ℕ} (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (ks : Fin n → Kind) (f : Fin n → Data) : Prop :=
  ∀ i, GuardedRootCode.candidates E G (f i) = {ks i}

/-- Actual singleton declarations in the prescribed finite role domains. -/
def Fits {n : ℕ} (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (roles : Fin n → Finset Kind) (f : Fin n → Data) : Prop :=
  ∀ i, DecodedMatchingCatalogue.DeclaredIn E G (roles i) (f i)

omit [DecidableEq Block] in
theorem fits_iff_assignment {n : ℕ} (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (roles : Fin n → Finset Kind) (f : Fin n → Data) :
    Fits E G roles f ↔ ∃ ks ∈ assignments roles, Declarations E G ks f := by
  constructor
  · intro h
    choose ks hmem hdecl using h
    exact ⟨ks, (mem_assignments _ _).mpr hmem, hdecl⟩
  · rintro ⟨ks, hks, hdecl⟩ i
    exact ⟨ks i, (mem_assignments _ _).mp hks i, hdecl i⟩

theorem fork_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (ks : Fin 3 → Kind) (b : Block) (f : Fin 3 → Data) :
    (∀ A ∈ (fork ks b).atoms, Holds E block G J f A) ↔
      Declarations E G ks f ∧ Relation block G b (f 0) (f 1) ∧
      Relation block G b (f 0) (f 2) ∧ f 1 ≠ f 2 := by
  simp only [fork, forkAtoms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

theorem copyError_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (ks : Fin 2 → Kind) (b : Block) (f : Fin 2 → Data) :
    (∀ A ∈ (copyError ks b).atoms, Holds E block G J f A) ↔
      Declarations E G ks f ∧ Relation block G b (f 0) (f 1) := by
  simp only [copyError, copyErrorAtoms, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

theorem forwardError_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (ks : Fin 5 → Kind) (f : Fin 5 → Data) :
    (∀ A ∈ (forwardError S ks).atoms, Holds E block G J f A) ↔
      Declarations E G ks f ∧ Relation block G S.jc (f 0) (f 1) ∧
      Relation block G S.kc (f 0) (f 2) ∧ Relation block G S.time (f 3) (f 1) ∧
      Relation block G S.time (f 4) (f 2) ∧ f 3 ≠ f 4 := by
  simp only [forwardError, forwardAtoms, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

theorem reverseError_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (ks : Fin 5 → Kind) (f : Fin 5 → Data) :
    (∀ A ∈ (reverseError S ks).atoms, Holds E block G J f A) ↔
      Declarations E G ks f ∧ Relation block G S.jc (f 0) (f 2) ∧
      Relation block G S.kc (f 1) (f 3) ∧ Relation block G S.time (f 4) (f 2) ∧
      Relation block G S.time (f 4) (f 3) ∧ f 0 ≠ f 1 := by
  simp only [reverseError, reverseAtoms, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

theorem leafPairError_atoms_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (ks : Fin 3 → Kind) (f : Fin 3 → Data) :
    (∀ A ∈ (leafPairError S ks).atoms, Holds E block G J f A) ↔
      Declarations E G ks f ∧ Relation block G S.time (f 0) (f 1) ∧
      Relation block G S.time (f 0) (f 2) ∧ Relation block G S.time (f 1) (f 2) := by
  simp only [leafPairError, leafPairAtoms, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Kind] in
/-- Two actual relation endpoints already have their complete two-position guard. -/
theorem weakGuarded_two_of_relation (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (b : Block) (f : Fin 2 → Data)
    (h : Relation block G b (f 0) (f 1)) : WeakCoreGuarded G f := by
  intro i j hne
  fin_cases i <;> fin_cases j
  · exact False.elim (hne rfl)
  · exact relation_shadow block G b h
  · exact RootShadow.adjacent_symm G (relation_shadow block G b h)
  · exact False.elim (hne rfl)

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Kind] in
theorem weakGuarded_three_of_relations (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (b : Block) (f : Fin 3 → Data)
    (h01 : Relation block G b (f 0) (f 1))
    (h02 : Relation block G b (f 0) (f 2))
    (h12 : Relation block G b (f 1) (f 2)) : WeakCoreGuarded G f := by
  have h := coreGuarded_three G (f 0) (f 1) (f 2)
    (relation_shadow block G b h01) (relation_shadow block G b h02)
    (relation_shadow block G b h12)
  have hf : (![f 0, f 1, f 2] : Fin 3 → Data) = f := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at h
  intro i j hne
  exact h i j (fun hij => hne (congrArg f hij))

def CapacityLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (C : CapacitySpec Kind Block) : Prop :=
  ∀ f : Fin 3 → Data, Fits E G ![C.sources, C.targets, C.targets] f →
    WeakCoreGuarded G f → Relation block G C.block (f 0) (f 1) →
    Relation block G C.block (f 0) (f 2) → f 1 = f 2

/-- Copying is a property of the actual singleton state declarations. -/
def CopyLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (sources targets : Finset Kind)
    (allowed : Finset (Kind × Kind)) (b : Block) : Prop :=
  ∀ ks ∈ assignments ![sources, targets], ∀ f : Fin 2 → Data,
    Declarations E G ks f → Relation block G b (f 0) (f 1) → (ks 0, ks 1) ∈ allowed

def ForwardLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Prop :=
  ∀ f : Fin 5 → Data, Fits E G (forwardRoles S) f → WeakCoreGuarded G f →
    Relation block G S.jc (f 0) (f 1) → Relation block G S.kc (f 0) (f 2) →
    Relation block G S.time (f 3) (f 1) → Relation block G S.time (f 4) (f 2) → f 3 = f 4

def ReverseLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Prop :=
  ∀ f : Fin 5 → Data, Fits E G (reverseRoles S) f → WeakCoreGuarded G f →
    Relation block G S.jc (f 0) (f 2) → Relation block G S.kc (f 1) (f 3) →
    Relation block G S.time (f 4) (f 2) → Relation block G S.time (f 4) (f 3) → f 0 = f 1

def LeafPairLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Prop :=
  ∀ f : Fin 3 → Data, Fits E G (leafPairRoles S) f →
    Relation block G S.time (f 0) (f 1) → Relation block G S.time (f 0) (f 2) →
    ¬ Relation block G S.time (f 1) (f 2)

theorem weakFree_capacityFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (C : CapacitySpec Kind Block) :
    WeakFree E block (capacityFamily C) G J ↔ CapacityLaw E block G C := by
  constructor
  · intro hfree f hfit hguard h01 h02
    by_contra hne
    obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
    apply hfree (fork ks C.block) ((mem_generated _ _ _).mpr ⟨ks, hks, rfl⟩)
    exact ⟨f, hguard, (fork_atoms_iff E block G J ks C.block f).mpr ⟨hdecl, h01, h02, hne⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, h01, h02, hne⟩ := (fork_atoms_iff E block G J ks C.block f).mp hatoms
    exact hne (hlaw f ((fits_iff_assignment E G _ f).mpr ⟨ks, hks, hdecl⟩) hguard h01 h02)

theorem weakFree_copyFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3)
    (sources targets : Finset Kind) (allowed : Finset (Kind × Kind)) (b : Block) :
    WeakFree E block (copyFamily sources targets allowed b) G J ↔
      CopyLaw E block G sources targets allowed b := by
  constructor
  · intro hfree ks hks f hdecl hrel
    by_contra hbad
    apply hfree (copyError ks b)
      ((mem_generated _ _ _).mpr ⟨ks, Finset.mem_filter.mpr ⟨hks, hbad⟩, rfl⟩)
    exact ⟨f, weakGuarded_two_of_relation block G b f hrel,
      (copyError_atoms_iff E block G J ks b f).mpr ⟨hdecl, hrel⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨hks, hbad⟩ := Finset.mem_filter.mp hks
    obtain ⟨f, _, hatoms⟩ := hocc
    obtain ⟨hdecl, hrel⟩ := (copyError_atoms_iff E block G J ks b f).mp hatoms
    exact hbad (hlaw ks hks f hdecl hrel)

theorem weakFree_forwardFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    WeakFree E block (forwardFamily S) G J ↔ ForwardLaw E block G S := by
  constructor
  · intro hfree f hfit hguard hj hk ht hu
    by_contra hne
    obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
    apply hfree (forwardError S ks) ((mem_generated _ _ _).mpr ⟨ks, hks, rfl⟩)
    exact ⟨f, hguard, (forwardError_atoms_iff E block G J S ks f).mpr
      ⟨hdecl, hj, hk, ht, hu, hne⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, hj, hk, ht, hu, hne⟩ :=
      (forwardError_atoms_iff E block G J S ks f).mp hatoms
    exact hne (hlaw f ((fits_iff_assignment E G _ f).mpr ⟨ks, hks, hdecl⟩)
      hguard hj hk ht hu)

theorem weakFree_reverseFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    WeakFree E block (reverseFamily S) G J ↔ ReverseLaw E block G S := by
  constructor
  · intro hfree f hfit hguard hj hk ht hu
    by_contra hne
    obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
    apply hfree (reverseError S ks) ((mem_generated _ _ _).mpr ⟨ks, hks, rfl⟩)
    exact ⟨f, hguard, (reverseError_atoms_iff E block G J S ks f).mpr
      ⟨hdecl, hj, hk, ht, hu, hne⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, hj, hk, ht, hu, hne⟩ :=
      (reverseError_atoms_iff E block G J S ks f).mp hatoms
    exact hne (hlaw f ((fits_iff_assignment E G _ f).mpr ⟨ks, hks, hdecl⟩)
      hguard hj hk ht hu)

theorem weakFree_leafPairFamily_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    WeakFree E block (leafPairFamily S) G J ↔ LeafPairLaw E block G S := by
  constructor
  · intro hfree f hfit ht hu hbad
    obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
    apply hfree (leafPairError S ks) ((mem_generated _ _ _).mpr ⟨ks, hks, rfl⟩)
    exact ⟨f, weakGuarded_three_of_relations block G S.time f ht hu hbad,
      (leafPairError_atoms_iff E block G J S ks f).mpr ⟨hdecl, ht, hu, hbad⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨f, _, hatoms⟩ := hocc
    obtain ⟨hdecl, ht, hu, hbad⟩ := (leafPairError_atoms_iff E block G J S ks f).mp hatoms
    exact hlaw f ((fits_iff_assignment E G _ f).mpr ⟨ks, hks, hdecl⟩) ht hu hbad

theorem weakFree_union (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (L K : Finset (Pattern Kind Block)) :
    WeakFree E block (L ∪ K) G J ↔ WeakFree E block L G J ∧ WeakFree E block K G J := by
  constructor
  · intro h
    exact ⟨fun P hP => h P (Finset.mem_union_left K hP),
      fun P hP => h P (Finset.mem_union_right L hP)⟩
  · rintro ⟨hL, hK⟩ P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact hL P hP
    · exact hK P hP

theorem weakFree_capacities_iff (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    WeakFree E block (capacities S) G J ↔
      ∀ i : Fin 10, CapacityLaw E block G (capacitySpecs S i) := by
  constructor
  · intro h i
    apply (weakFree_capacityFamily_iff E block G J _).mp
    intro P hP
    exact h P (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hP⟩)
  · intro h P hP
    obtain ⟨i, _, hP⟩ := Finset.mem_biUnion.mp hP
    exact (weakFree_capacityFamily_iff E block G J _).mpr (h i) P hP

/-- The concrete semantic laws; each follows from the generated forbidden
patterns, rather than serving as an assumed extraction certificate. -/
structure Laws (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Prop where
  capacity : ∀ i : Fin 10, CapacityLaw E block G (capacitySpecs S i)
  copyJ : CopyLaw E block G S.masters S.horizontals S.jCopies S.jc
  copyK : CopyLaw E block G S.kSources S.outputs S.kCopies S.kc
  forward : ForwardLaw E block G S
  reverse : ReverseLaw E block G S
  leafPair : LeafPairLaw E block G S

/-- Exact interpretation of the actual expanded catalogue, including both
directions and all compatible coincidences among master roles. -/
theorem free_catalogue_iff (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    Free E block (catalogue S) G J ↔ Laws E block G S := by
  change Free E block (expand (logicalCatalogue S)) G J ↔ _
  rw [← weakFree_iff_expand]
  simp only [logicalCatalogue, weakFree_union, weakFree_capacities_iff,
    weakFree_copyFamily_iff, weakFree_forwardFamily_iff, weakFree_reverseFamily_iff,
    weakFree_leafPairFamily_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hc, hj⟩, hk⟩, hf⟩, hr⟩, hl⟩
    exact ⟨hc, hj, hk, hf, hr, hl⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.capacity, h.copyJ⟩, h.copyK⟩, h.forward⟩, h.reverse⟩, h.leafPair⟩

end TuranUniversality.StructuralThree.ComputationalSemantics
