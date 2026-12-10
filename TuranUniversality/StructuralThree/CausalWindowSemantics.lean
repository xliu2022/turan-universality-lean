module

public import TuranUniversality.StructuralThree.CausalWindowGrammar

@[expose] public section

/-! # Exact finite-window semantics on the original graph

The table law refers to actual singleton declarations and existing root-block
incidences. The forward interface accepts the existing complete H/V arrow
certificates on a covered support and proves that their actual master labels
belong to the table. Overlap is handled by compatible logical identifications.
-/

namespace TuranUniversality.StructuralThree.CausalWindowSemantics

open DecodedGuardedPatterns DecodedPatternFamilies DecodedIdentifications
  DecodedIdentificationFamilies DecodedMatchingCatalogue ComputationalGrammar
  ComputationalSemantics ComputationalArrows CausalCommutationGrammar
  CausalCommutationSemantics CausalWindowGrammar

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Kind]

set_option backward.isDefEq.respectTransparency false

theorem tableError_atoms_iff {n h v : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (W : Window n h v)
    (ks : Fin (count n h v) → Kind) (f : Fin (count n h v) → Data) :
    (∀ a ∈ (tableError S W ks).atoms, Holds E block G J f a) ↔
      Declarations E G ks f ∧ EdgesHold block G (physicalEdges S W) f := by
  simp only [tableError, Finset.forall_mem_union, declarationAtoms, relationAtoms,
    Finset.forall_mem_image, Finset.mem_univ, forall_const, Holds]
  rfl

/-- Every present guarded typed physical diagram has an allowed master word. -/
def TableLaw {n h v : ℕ} (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) : Prop :=
  ∀ ks ∈ assignments (roles S W), ∀ f : Fin (count n h v) → Data,
    Declarations E G ks f → WeakCoreGuarded G f →
    EdgesHold block G (physicalEdges S W) f → (fun i => ks (cell i)) ∈ allowed

theorem weakFree_logicalFamily_iff {n h v : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) :
    WeakFree E block (logicalFamily S W allowed) G J ↔ TableLaw E block G S W allowed := by
  constructor
  · intro hfree ks hks f hdecl hguard hedges
    by_contra hbad
    apply hfree (tableError S W ks)
      ((mem_generated _ _ _).mpr ⟨ks, Finset.mem_filter.mpr ⟨hks, hbad⟩, rfl⟩)
    exact ⟨f, hguard, (tableError_atoms_iff E block G J S W ks f).mpr ⟨hdecl, hedges⟩⟩
  · intro hlaw P hP hocc
    obtain ⟨ks, hks, rfl⟩ := (mem_generated _ _ _).mp hP
    obtain ⟨hks, hbad⟩ := Finset.mem_filter.mp hks
    obtain ⟨f, hguard, hatoms⟩ := hocc
    obtain ⟨hdecl, hedges⟩ := (tableError_atoms_iff E block G J S W ks f).mp hatoms
    exact hbad (hlaw ks hks f hdecl hguard hedges)

theorem free_family_iff {n h v : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind)) :
    Free E block (CausalWindowGrammar.family S W allowed) G J ↔
      TableLaw E block G S W allowed := by
  rw [CausalWindowGrammar.family, ← weakFree_iff_expand, weakFree_logicalFamily_iff]

omit [DecidableEq Block] in
theorem kind_mem_of_declared (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (K : Finset Kind) {a : Data} {k : Kind}
    (ha : GuardedRootCode.candidates E G a = {k}) (hK : DeclaredIn E G K a) : k ∈ K := by
  obtain ⟨s, hs, hsa⟩ := hK
  have hks : k = s := Finset.singleton_inj.mp (ha.symm.trans hsa)
  exact hks ▸ hs

/-- The actual labels of any complete finite H/V window satisfy the
specified table. All ports are extracted from the actual arrow witnesses. -/
theorem actual_window_legal {n h v : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (W : Window n h v)
    (allowed : Finset (Fin n → Kind))
    (hfree : Free E block (CausalWindowGrammar.family S W allowed) G J)
    (A : Finset Data) (hcover : DecodedMatchingExtraction.Covered G A)
    (c : Fin n → Data) (labels : Fin n → Kind)
    (hcA : ∀ i, c i ∈ A) (hlabels : ∀ i, labels i ∈ S.masters)
    (hc : ∀ i, GuardedRootCode.candidates E G (c i) = {labels i})
    (hH : ∀ i, Horizontal E block G S A (c (W.hSource i)) (c (W.hTarget i)))
    (hV : ∀ i, Vertical E block G S A (c (W.vSource i)) (c (W.vTarget i))) :
    labels ∈ allowed := by
  classical
  have hH' (i : Fin h) : ∃ p ∈ A,
      UnitJ E block G S (c (W.hSource i)) p ∧ SuccessorR E block G S p (c (W.hTarget i)) :=
    (hH i).2.2
  have hV' (i : Fin v) : ∃ p ∈ A, ∃ q ∈ A,
      UnitJ E block G S (c (W.vSource i)) p ∧ UnitK E block G S (c (W.vSource i)) q ∧
      TimeH E block G S (c (W.vTarget i)) p ∧ TimeB E block G S (c (W.vTarget i)) q :=
    (hV i).2.2
  choose hp hhp hj hr using hH'
  choose vh hvh vb hvb vj vk vt vu using hV'
  let f := assignment c hp vh vb
  have hcRoles (i : Fin n) : DeclaredIn E G (cellRoles S W i) (c i) := by
    refine ⟨labels i, Finset.mem_filter.mpr ⟨hlabels i, ?_⟩, hc i⟩
    constructor
    · intro j hji
      have hk := (vk j).1
      rw [hji] at hk
      exact kind_mem_of_declared E G S.kSources (hc i) hk
    · intro j hji
      have ht := (vt j).1
      rw [hji] at ht
      exact kind_mem_of_declared E G S.timeCenters (hc i) ht
  have hfit : Fits E G (roles S W) f := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [f, roles, assignment, Fin.addCases_left, Fin.addCases_right] using hcRoles j
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simpa only [f, roles, assignment, Fin.addCases_left, Fin.addCases_right] using (hj k).2.1
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro l
          simpa only [f, roles, assignment, Fin.addCases_left, Fin.addCases_right] using
            declaredIn_inter E G _ _ _ (vj l).2.1 (vt l).2.1
        · intro l
          simpa only [f, roles, assignment, Fin.addCases_left, Fin.addCases_right] using (vk l).2.1
  have hfA : ∀ i, f i ∈ A := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [f, assignment, Fin.addCases_left, Fin.addCases_right] using hcA j
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro k
        simpa only [f, assignment, Fin.addCases_left, Fin.addCases_right] using hhp k
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro l
          simpa only [f, assignment, Fin.addCases_left, Fin.addCases_right] using hvh l
        · intro l
          simpa only [f, assignment, Fin.addCases_left, Fin.addCases_right] using hvb l
  have hedge : EdgesHold block G (physicalEdges S W) f := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
      rcases Finset.mem_insert.mp he with rfl | he
      · simpa [f] using (hj i).2.2
      · have heq := Finset.mem_singleton.mp he
        subst e
        simpa [f] using (hr i).2.2
    · obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
      simp only [vEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · simpa [f] using (vj i).2.2
      · simpa [f] using (vk i).2.2
      · simpa [f] using (vt i).2.2
      · simpa [f] using (vu i).2.2
  obtain ⟨ks, hks, hdecl⟩ := (fits_iff_assignment E G _ f).mp hfit
  have hgood := (free_family_iff E block G J S W allowed).mp hfree ks hks f hdecl
    (weakGuarded_of_covered G A hcover f hfA) hedge
  have heq : (fun i => ks (cell i)) = labels := by
    funext i
    have hki := hdecl (cell i)
    simp only [f, assignment_cell] at hki
    exact Finset.singleton_inj.mp (hki.symm.trans (hc i))
  simpa only [heq] using hgood

end TuranUniversality.StructuralThree.CausalWindowSemantics
