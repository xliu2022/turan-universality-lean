module

public import TuranUniversality.StructuralThree.CausalCommutationGrammar
public import TuranUniversality.StructuralThree.ComputationalArrows

@[expose] public section

/-! # Exact semantics of present commuting squares

Avoidance is equivalent to the guarded equality law, including overlapping
logical roles. On a covered support every actual H/V square therefore
commutes. No missing arrow is asserted to exist by the positive grammar.
-/

namespace TuranUniversality.StructuralThree.CausalCommutationSemantics

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedMatchingCatalogue ComputationalGrammar
  ComputationalSemantics ComputationalArrows CausalCommutationGrammar

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Kind]

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def EdgesHold {n : ℕ} (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (edges : Finset (Edge (Block := Block) n)) (f : Fin n → Data) : Prop :=
  ∀ e ∈ edges, Relation block G e.1 (f e.2.1) (f e.2.2)

theorem equalityError_atoms_iff {n : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (ks : Fin n → Kind)
    (edges : Finset (Edge (Block := Block) n)) (left right : Fin n) (f : Fin n → Data) :
    (∀ a ∈ (equalityError ks edges left right).atoms, Holds E block G J f a) ↔
      Declarations E G ks f ∧ EdgesHold block G edges f ∧ f left ≠ f right := by
  simp only [equalityError, Finset.forall_mem_union, declarationAtoms, relationAtoms,
    Finset.forall_mem_image, Finset.mem_univ, forall_const,
    Finset.mem_singleton, forall_eq, Holds]
  change (Declarations E G ks f ∧ EdgesHold block G edges f) ∧ f left ≠ f right ↔ _
  tauto

def SquareLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Prop :=
  ∀ f : Fin 11 → Data, Fits E G (squareRoles S) f → WeakCoreGuarded G f →
    EdgesHold block G (squareEdges S) f → f 3 = f 4

theorem weakFree_logicalSquares_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    WeakFree E block (logicalSquares S) G J ↔ SquareLaw E block G S := by
  constructor
  · intro hfree f hfit hguard hedges
    by_contra hne
    obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
    apply hfree (squareError S ks) ((mem_generated _ _ _).mpr ⟨ks, hks, rfl⟩)
    exact ⟨f, hguard, (equalityError_atoms_iff E block G J ks _ 3 4 f).mpr
      ⟨hdecl, hedges, hne⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ P).mp hP
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, hedges, hne⟩ :=
      (equalityError_atoms_iff E block G J ks _ 3 4 f).mp hatoms
    exact hne (hlaw f ((fits_iff_assignment E G _ f).mpr ⟨ks, hks, hdecl⟩)
      hguard hedges)

/-- Exact logical semantics after enumerating all compatible identifications. -/
theorem free_squares_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) :
    Free E block (squares S) G J ↔ SquareLaw E block G S := by
  rw [squares, ← weakFree_iff_expand, weakFree_logicalSquares_iff]

omit [DecidableEq Block] in
theorem declaredIn_inter (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (A B : Finset Kind) (a : Data)
    (hA : DeclaredIn E G A a) (hB : DeclaredIn E G B a) :
    DeclaredIn E G (A ∩ B) a := by
  obtain ⟨s, hs, hsa⟩ := hA
  obtain ⟨t, ht, hta⟩ := hB
  have hst : s = t := Finset.singleton_inj.mp (hsa.symm.trans hta)
  subst t
  exact ⟨s, Finset.mem_inter.mpr ⟨hs, ht⟩, hsa⟩

/-- Both present paths around the actual square have the same endpoint.
The witnesses are allowed to overlap; only unequal endpoints would create
a forbidden pattern. -/
theorem commute_of_free
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (squares S) G J) (hcover : DecodedMatchingExtraction.Covered G A)
    {a b c d e : Data}
    (hab : Horizontal E block G S A a b) (hac : Vertical E block G S A a c)
    (hcd : Horizontal E block G S A c d) (hbe : Vertical E block G S A b e) : d = e := by
  obtain ⟨ha, hb, h₀, hh₀, hj₀, hr₀⟩ := hab
  obtain ⟨_, hc, h₁, hh₁, k₁, hk₁, hj₁, hu₁, ht₁, hv₁⟩ := hac
  obtain ⟨_, hd, h₂, hh₂, hj₂, hr₂⟩ := hcd
  obtain ⟨_, he, h₃, hh₃, k₃, hk₃, hj₃, hu₃, ht₃, hv₃⟩ := hbe
  apply (free_squares_iff E block G J S).mp hfree
    ![a, b, c, d, e, h₀, h₁, k₁, h₂, h₃, k₃]
  · intro i
    fin_cases i
    · exact declaredIn_inter E G _ _ _ hj₀.1 hu₁.1
    · exact declaredIn_inter E G _ _ _ hr₀.2.1 hu₃.1
    · exact declaredIn_inter E G _ _ _ hj₂.1 ht₁.1
    · exact hr₂.2.1
    · exact ht₃.1
    · exact hj₀.2.1
    · exact declaredIn_inter E G _ _ _ hj₁.2.1 ht₁.2.1
    · exact hu₁.2.1
    · exact hj₂.2.1
    · exact declaredIn_inter E G _ _ _ hj₃.2.1 ht₃.2.1
    · exact hu₃.2.1
  · apply weakGuarded_of_covered G A hcover
    intro i
    fin_cases i <;> assumption
  · intro edge hedge
    simp only [squareEdges, Finset.mem_insert, Finset.mem_singleton] at hedge
    rcases hedge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hj₀.2.2
    · exact hr₀.2.2
    · exact hj₁.2.2
    · exact hu₁.2.2
    · exact ht₁.2.2
    · exact hv₁.2.2
    · exact hj₂.2.2
    · exact hr₂.2.2
    · exact hj₃.2.2
    · exact hu₃.2.2
    · exact ht₃.2.2
    · exact hv₃.2.2

theorem horizontalError_atoms_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (ks : Fin 3 → Kind) (f : Fin 3 → Data) :
    (∀ a ∈ (horizontalError S ks).atoms, Holds E block G J f a) ↔
      Declarations E G ks f ∧ Relation block G S.jc (f 0) (f 1) ∧
        Relation block G S.rc (f 1) (f 2) := by
  simp only [horizontalError, Finset.forall_mem_insert, Finset.mem_singleton,
    forall_eq, Holds]
  simp [Declarations, Fin.forall_fin_succ, and_assoc]

def HorizontalLaw (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (allowed : Finset (Kind × Kind)) : Prop :=
  ∀ ks ∈ assignments (horizontalRoles S), ∀ f : Fin 3 → Data,
    Declarations E G ks f → WeakCoreGuarded G f →
    Relation block G S.jc (f 0) (f 1) → Relation block G S.rc (f 1) (f 2) →
    (ks 0, ks 2) ∈ allowed

theorem weakFree_logicalHorizontal_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (allowed : Finset (Kind × Kind)) :
    WeakFree E block (logicalHorizontal S allowed) G J ↔
      HorizontalLaw E block G S allowed := by
  constructor
  · intro hfree ks hks f hdecl hguard hj hr
    by_contra hbad
    apply hfree (horizontalError S ks)
      ((mem_generated _ _ _).mpr ⟨ks, Finset.mem_filter.mpr ⟨hks, hbad⟩, rfl⟩)
    exact ⟨f, hguard, (horizontalError_atoms_iff E block G J S ks f).mpr ⟨hdecl, hj, hr⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ _).mp hP
    obtain ⟨hks, hbad⟩ := Finset.mem_filter.mp hks
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, hj, hr⟩ := (horizontalError_atoms_iff E block G J S ks f).mp hatoms
    exact hbad (hlaw ks hks f hdecl hguard hj hr)

theorem free_horizontal_iff
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (allowed : Finset (Kind × Kind)) :
    Free E block (horizontal S allowed) G J ↔ HorizontalLaw E block G S allowed := by
  rw [horizontal, ← weakFree_iff_expand, weakFree_logicalHorizontal_iff]

/-- The horizontal table governs the actual singleton declarations at
both endpoint masters, not an auxiliary labeling supplied by the caller. -/
theorem horizontal_allowed_of_free
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (allowed : Finset (Kind × Kind))
    (hfree : Free E block (horizontal S allowed) G J)
    (hcover : DecodedMatchingExtraction.Covered G A)
    {a b : Data} {s t : Kind} (ha : GuardedRootCode.candidates E G a = {s})
    (hb : GuardedRootCode.candidates E G b = {t})
    (hab : Horizontal E block G S A a b) : (s,t) ∈ allowed := by
  obtain ⟨haA, hbA, h, hhA, hj, hr⟩ := hab
  obtain ⟨s', hs, has⟩ := hj.1
  obtain ⟨u, hu, hhu⟩ := hj.2.1
  obtain ⟨t', ht, hbt⟩ := hr.2.1
  have hss : s = s' := Finset.singleton_inj.mp (ha.symm.trans has)
  have htt : t = t' := Finset.singleton_inj.mp (hb.symm.trans hbt)
  subst s'
  subst t'
  apply (free_horizontal_iff E block G J S allowed).mp hfree ![s,u,t] _ ![a,h,b]
  · intro i
    fin_cases i
    · exact ha
    · exact hhu
    · exact hb
  · apply weakGuarded_of_covered G A hcover
    intro i
    fin_cases i <;> assumption
  · exact hj.2.2
  · exact hr.2.2
  · apply (mem_assignments _ _).mpr
    intro i
    fin_cases i <;> assumption

end TuranUniversality.StructuralThree.CausalCommutationSemantics
