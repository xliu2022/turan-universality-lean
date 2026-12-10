module

public import TuranUniversality.StructuralThree.FiniteReservoirModel
public import TuranUniversality.StructuralThree.StructuralWindowCompiler

@[expose] public section

/-! # Actual local and causal legality of finite reservoirs

The completed same-side links of a reservoir contain no opposite-side
physical incidence. This proves all capacities, copy laws, phase laws,
commuting-square rules and every nonempty H/V window rule directly on
the actual graph. It is a special legality proof for the empty physical
relations, not an assertion that arbitrary saturation preserves legality.
-/

namespace TuranUniversality.StructuralThree.FiniteReservoirLegality

open Weighted StructuralPhysicalTypes FiniteReservoirModel DecodedGuardedPatterns DecodedMatchingRules
  DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics
  CausalCommutationGrammar CausalCommutationSemantics CausalWindowGrammar
  CausalWindowSemantics

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (Kind State terminal) Module)
  (n : ℕ) (hq : 0 < Fintype.card Roots)
  (hmodules : ∀ e, S.modules e = modules terminal initial seed e)

local notation "E" => codePairs S.codes
local notation "G" => graph S n
local notation "D" => Data (Kind State terminal) n

include hq
theorem declaredIn_iff (T : Finset (Kind State terminal)) (a : D) :
    DeclaredIn E G T a ↔ a.1 ∈ T := by
  simp [DeclaredIn, FiniteReservoirModel.declared S n hq]

theorem kind_eq_of_declared {a : D} {k : Kind State terminal}
    (h : GuardedRootCode.candidates E G a = {k}) : a.1 = k := by
  rw [FiniteReservoirModel.declared S n hq] at h
  exact Finset.singleton_inj.mp h

include hmodules
theorem no_cross (e : Module) {a b : D}
    (ha : DeclaredIn E G (modules terminal initial seed e).leftTypes a)
    (hb : DeclaredIn E G (modules terminal initial seed e).rightTypes b) :
    ¬ Relation S.rootBlock G (some e) a b := by
  have ha' := (declaredIn_iff terminal S n hq _ a).mp ha
  have hb' := (declaredIn_iff terminal S n hq _ b).mp hb
  rw [← hmodules e] at ha' hb'
  exact FiniteReservoirModel.no_cross_relation S n e ha' hb'

theorem no_jc {a b : D} (ha : DeclaredIn E G (masters terminal) a)
    (hb : DeclaredIn E G (horizontals terminal) b) :
    ¬ Relation S.rootBlock G (some 0) a b := by
  apply no_cross terminal initial seed S n hq hmodules 0
  · simpa [modules] using ha
  · simpa [modules] using hb

theorem no_rc {a b : D} (ha : DeclaredIn E G (horizontals terminal) a)
    (hb : DeclaredIn E G (masters terminal) b) :
    ¬ Relation S.rootBlock G (some 1) a b := by
  apply no_cross terminal initial seed S n hq hmodules 1
  · simpa [modules] using ha
  · simpa [modules] using hb

theorem no_kc {a b : D} (ha : DeclaredIn E G (nonterminalMasters terminal) a)
    (hb : DeclaredIn E G (outputs terminal) b) :
    ¬ Relation S.rootBlock G (some 2) a b := by
  apply no_cross terminal initial seed S n hq hmodules 2
  · simpa [modules] using ha
  · simpa [modules] using hb

theorem no_time {a b : D} (ha : DeclaredIn E G (timeCenters terminal initial) a)
    (hb : DeclaredIn E G (timeHorizontals terminal ∪ outputs terminal) b) :
    ¬ Relation S.rootBlock G (some 3) a b := by
  apply no_cross terminal initial seed S n hq hmodules 3
  · simpa [modules] using ha
  · simpa [modules] using hb

omit hq hmodules in
theorem declaredIn_mono {X Y : Finset (Kind State terminal)} (h : X ⊆ Y) {a : D}
    (ha : DeclaredIn E G X a) : DeclaredIn E G Y a := by
  obtain ⟨k, hk, hd⟩ := ha
  exact ⟨k, h hk, hd⟩

theorem computational_laws : Laws E S.rootBlock G (schema terminal initial) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i f hfit _ h01 _
    have h0 := hfit 0
    have h1 := hfit 1
    fin_cases i
    · exact False.elim (no_jc terminal initial seed S n hq hmodules h0 h1 h01)
    · exact False.elim (no_jc terminal initial seed S n hq hmodules h1 h0
        (relation_symm S.rootBlock G _ h01))
    · exact False.elim (no_rc terminal initial seed S n hq hmodules h0 h1 h01)
    · exact False.elim (no_rc terminal initial seed S n hq hmodules h1 h0
        (relation_symm S.rootBlock G _ h01))
    · exact False.elim (no_kc terminal initial seed S n hq hmodules h0 h1 h01)
    · exact False.elim (no_kc terminal initial seed S n hq hmodules h1 h0
        (relation_symm S.rootBlock G _ h01))
    · exact False.elim (no_time terminal initial seed S n hq hmodules h0
        (declaredIn_mono terminal S n Finset.subset_union_left h1) h01)
    · exact False.elim (no_time terminal initial seed S n hq hmodules h1
        (declaredIn_mono terminal S n Finset.subset_union_left h0)
        (relation_symm S.rootBlock G _ h01))
    · exact False.elim (no_time terminal initial seed S n hq hmodules h0
        (declaredIn_mono terminal S n Finset.subset_union_right h1) h01)
    · exact False.elim (no_time terminal initial seed S n hq hmodules h1
        (declaredIn_mono terminal S n Finset.subset_union_right h0)
        (relation_symm S.rootBlock G _ h01))
  · intro ks hks f hd hr
    have hm := (mem_assignments _ _).mp hks
    exact False.elim (no_jc terminal initial seed S n hq hmodules
      ⟨ks 0, hm 0, hd 0⟩ ⟨ks 1, hm 1, hd 1⟩ hr)
  · intro ks hks f hd hr
    have hm := (mem_assignments _ _).mp hks
    exact False.elim (no_kc terminal initial seed S n hq hmodules
      ⟨ks 0, hm 0, hd 0⟩ ⟨ks 1, hm 1, hd 1⟩ hr)
  · intro f hf _ hj _ _ _
    exact False.elim (no_jc terminal initial seed S n hq hmodules
      (declaredIn_mono terminal S n
        (nonterminalMasters_subset terminal) (hf 0))
      (declaredIn_mono terminal S n
        (timeHorizontals_subset terminal) (hf 1)) hj)
  · intro f hf _ hj _ _ _
    exact False.elim (no_jc terminal initial seed S n hq hmodules (hf 0)
      (declaredIn_mono terminal S n
        (timeHorizontals_subset terminal) (hf 2)) hj)
  · intro f hf ht _ _
    exact no_time terminal initial seed S n hq hmodules (hf 0)
      (declaredIn_mono terminal S n Finset.subset_union_left (hf 1)) ht

theorem permissions_free (J : RGraph (Roots ⊕ D) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.permissions terminal initial seed) G J := by
  apply (ElementaryTypeRules.free_iff (StructuralLocalGrammar.Allowed terminal initial seed)
    E S.rootBlock G J).mpr
  intro b s t a c ha hc hr
  by_cases hst : s = t
  · have hs := kind_eq_of_declared terminal S n hq ha
    have ht := kind_eq_of_declared terminal S n hq hc
    obtain ⟨e, rfl, he⟩ := FiniteReservoirModel.relation_same_type_domain S n b
      (hs.trans (hst.trans ht.symm)) hr
    apply Or.inr
    rw [hmodules e] at he
    exact ⟨hs ▸ he, ht ▸ (hs.trans (hst.trans ht.symm) ▸ he)⟩
  · exact Or.inl hst

theorem no_phase (e : Module) (he : e = 4 ∨ e = 5 ∨ e = 6) {a b : D}
    (ha : DeclaredIn E G (StructuralPhaseRules.leftTypes (payload terminal)
      (seeds terminal initial seed)) a)
    (hb : DeclaredIn E G {phase terminal} b) :
    ¬ Relation S.rootBlock G (some e) a b := by
  apply no_cross terminal initial seed S n hq hmodules e
  · rcases he with rfl | rfl | rfl <;> simpa [modules, StructuralPhaseRules.leftTypes] using ha
  · rcases he with rfl | rfl | rfl <;> simpa [modules] using hb

omit hq hmodules in
theorem catalogue_free_of_no_relation (J : RGraph (Roots ⊕ D) 3)
    (X Y : Finset (Kind State terminal)) (b : Block)
    (hr : ∀ a c, DeclaredIn E G X a → DeclaredIn E G Y c → ¬ Relation S.rootBlock G b a c) :
    Free E S.rootBlock (DecodedMatchingCatalogue.catalogue X Y b) G J := by
  intro Q hQ
  obtain ⟨s, hs, t, ht, u, _, rfl⟩ := (DecodedMatchingCatalogue.mem_catalogue X Y b Q).mp hQ
  rintro ⟨f, _, hat⟩
  obtain ⟨h0,h1,_,h01,_⟩ :=
    (DecodedMatchingCatalogue.fork_atoms_iff E S.rootBlock G J s t u b f).mp hat
  exact hr (f 0) (f 1) ⟨s,hs,h0⟩ ⟨t,ht,h1⟩ h01

theorem phase_matching_free (J : RGraph (Roots ⊕ D) 3) (e : Module)
    (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Free E S.rootBlock (StructuralPhaseRules.matching (payload terminal)
      (seeds terminal initial seed) (phase terminal) (some e)) G J := by
  apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
  constructor
  · apply catalogue_free_of_no_relation terminal S n J
    exact fun _ _ ha hb => no_phase terminal initial seed S n hq hmodules e he ha hb
  · apply catalogue_free_of_no_relation terminal S n J
    intro a b ha hb hr
    exact no_phase terminal initial seed S n hq hmodules e he hb ha
      (relation_symm S.rootBlock G _ hr)

theorem phase_free (J : RGraph (Roots ⊕ D) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.phaseRules terminal initial seed) G J := by
  unfold StructuralLocalGrammar.phaseRules StructuralPhaseRules.family
  simp only [DecodedPatternFamilies.free_union]
  refine ⟨⟨⟨⟨phase_matching_free terminal initial seed S n hq hmodules J 4 (by simp),
    phase_matching_free terminal initial seed S n hq hmodules J 5 (by simp)⟩,
    phase_matching_free terminal initial seed S n hq hmodules J 6 (by simp)⟩, ?_⟩, ?_⟩
  · apply (StructuralPhaseRules.free_opposition_iff E S.rootBlock G J
      (payload terminal) (seeds terminal initial seed) (phase terminal) (some 4) (some 5)).mpr
    intro s t hst a b c _ ha hb _ hr
    apply no_phase terminal initial seed S n hq hmodules 4 (by simp) (a := a) (b := b)
      ?_ ⟨phase terminal, by simp, hb⟩ hr.1
    refine ⟨s, ?_, ha⟩
    rcases hst with ⟨rfl,_⟩ | ⟨hs,_⟩ <;> simp [StructuralPhaseRules.leftTypes, *]
  · intro Q hQ
    have hQ' := Finset.mem_singleton.mp hQ
    subst Q
    rintro ⟨f,_,hat⟩
    obtain ⟨h0,h1,_,_,h01,_⟩ :=
      (DecodedMatchingRules.singleAnchor_atoms_iff E S.rootBlock G J
        (payload terminal) (phase terminal) (some 4) f).mp hat
    exact no_phase terminal initial seed S n hq hmodules 4 (by simp)
      ⟨payload terminal, by simp [StructuralPhaseRules.leftTypes], h0⟩
      ⟨phase terminal, by simp, h1⟩ h01

theorem local_free (J : RGraph (Roots ⊕ D) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.family terminal initial seed) G J := by
  exact (StructuralLocalGrammar.free_laws_iff terminal initial seed E S.rootBlock G J).mpr
    ⟨computational_laws terminal initial seed S n hq hmodules,
      phase_free terminal initial seed S n hq hmodules J,
      permissions_free terminal initial seed S n hq hmodules J⟩

theorem causal_free (J : RGraph (Roots ⊕ D) 3) :
    Free E S.rootBlock (StructuralCausalRules.family terminal initial seed) G J := by
  apply (StructuralCausalRules.free_iff terminal initial seed E S.rootBlock G J).mpr
  refine ⟨local_free terminal initial seed S n hq hmodules J, ?_, ?_⟩
  · intro f hf _ hedges
    apply False.elim
    apply no_jc terminal initial seed S n hq hmodules
      (declaredIn_mono terminal S n Finset.inter_subset_left (hf 0)) (hf 5)
    exact hedges ((some 0),(0,5)) (by simp [squareEdges, schema])
  · intro ks hks f hd _ hj _
    have hm := (mem_assignments _ _).mp hks
    exact False.elim (no_jc terminal initial seed S n hq hmodules
      ⟨ks 0, hm 0, hd 0⟩ ⟨ks 1, hm 1, hd 1⟩ hj)

/-- Every diagram with at least one genuine H or V arrow is absent,
regardless of its finite table of permitted labels. -/
theorem window_free (J : RGraph (Roots ⊕ D) 3) {k h v : ℕ}
    (W : Window k h v) (allowed : Finset (Fin k → Kind State terminal))
    (hshape : 0 < h ∨ 0 < v) :
    Free E S.rootBlock (CausalWindowGrammar.family (schema terminal initial) W allowed) G J := by
  apply (CausalWindowSemantics.free_family_iff E S.rootBlock G J _ W allowed).mpr
  intro ks hks f hd _ hedges
  have hm := (mem_assignments _ _).mp hks
  apply False.elim
  rcases hshape with hh | hv
  · let i : Fin h := ⟨0,hh⟩
    have hs : ks (cell (W.hSource i)) ∈ masters terminal := by
      have hs := hm (cell (W.hSource i))
      simp only [roles, assignment_cell] at hs
      exact (Finset.mem_filter.mp hs).1
    have ht : ks (hPort i) ∈ horizontals terminal := by
      simpa only [roles, assignment_hPort, schema] using hm (hPort i)
    apply no_jc terminal initial seed S n hq hmodules
      ⟨_,hs,hd (cell (W.hSource i))⟩ ⟨_,ht,hd (hPort i)⟩
    apply hedges ((some 0),(cell (W.hSource i),hPort i))
    apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [hEdges, schema]⟩
  · let i : Fin v := ⟨0,hv⟩
    have hs : ks (cell (W.vSource i)) ∈ masters terminal := by
      have hs := hm (cell (W.vSource i))
      simp only [roles, assignment_cell] at hs
      exact (Finset.mem_filter.mp hs).1
    have ht : ks (vHPort i) ∈ horizontals terminal := by
      have ht := hm (vHPort i)
      simp only [roles, assignment_vHPort] at ht
      exact (Finset.mem_inter.mp ht).1
    apply no_jc terminal initial seed S n hq hmodules
      ⟨_,hs,hd (cell (W.vSource i))⟩ ⟨_,ht,hd (vHPort i)⟩
    apply hedges ((some 0),(cell (W.vSource i),vHPort i))
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [vEdges, schema]⟩

theorem tableFamily_free (J : RGraph (Roots ⊕ D) 3)
    (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
    (hshape : ∀ R ∈ rules, 0 < R.horizontal ∨ 0 < R.vertical) :
    Free E S.rootBlock (StructuralWindowCompiler.tableFamily terminal initial rules) G J := by
  induction rules with
  | nil => simp [StructuralWindowCompiler.tableFamily, Free]
  | cons R rules ih =>
    apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    exact ⟨window_free terminal initial seed S n hq hmodules J R.shape R.allowed
      (hshape R (by simp)), ih (fun T hT => hshape T (by simp [hT]))⟩

theorem rules_free (J : RGraph (Roots ⊕ D) 3)
    (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
    (hshape : ∀ R ∈ rules, 0 < R.horizontal ∨ 0 < R.vertical) :
    Free E S.rootBlock (StructuralWindowCompiler.family terminal initial seed rules) G J :=
  (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    ⟨causal_free terminal initial seed S n hq hmodules J,
      tableFamily_free terminal initial seed S n hq hmodules J rules hshape⟩

omit hq hmodules in
theorem outer_eq : RootedGraphSplit.outer G = G := by
  apply RGraph.ext
  ext e
  rw [RootedGraphSplit.mem_outer]
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  obtain ⟨r, hr⟩ := FiniteReservoirModel.isOuter S n e he
  exact ⟨r,Finset.mem_toLeft.mpr hr⟩

omit hq hmodules in
theorem inner_edges_empty : (RootedGraphSplit.inner G).edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨r,hr⟩ := FiniteReservoirModel.isOuter S n e (RootedGraphSplit.inner_edges_subset G he)
  have hleft := ((GuardedEndpointModel.mem_innerPart G e).mp he).2
  have hmem := Finset.mem_toLeft.mpr hr
  simp only [hleft, Finset.notMem_empty] at hmem

/-- This is avoidance of the actual complete compiled rooted family.
The only condition on the inner forbidden graph is a genuine edge. -/
theorem rooted_free {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty)
    (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
    (hshape : ∀ R ∈ rules, 0 < R.horizontal ∨ 0 < R.vertical) :
    RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily terminal initial seed P E S.rootBlock rules) G := by
  apply (StructuralWindowCompiler.model_iff terminal initial seed P E S.rootBlock rules G).mpr
  rw [outer_eq terminal S n]
  apply DecodedModelNormalization.of_conditions
  · exact RootedGraphSplit.endpointData_eq G
  · rintro ⟨f,hf⟩
    obtain ⟨e,he⟩ := hP
    have hh := hf e he
    rw [inner_edges_empty terminal S n] at hh
    exact Finset.notMem_empty _ hh
  · exact FiniteReservoirModel.isOuter S n
  · have hU : RootedGraphSplit.endpointData G = ∅ := by
      simp [RootedGraphSplit.endpointData, InnerEndpoints.endpoints, inner_edges_empty terminal S n]
      rfl
    simp [RootShadowEndpointBridge.ShadowIndependent, hU]
  · have hU : RootedGraphSplit.endpointData G = ∅ := by
      simp [RootedGraphSplit.endpointData, InnerEndpoints.endpoints, inner_edges_empty terminal S n]
      rfl
    simp [hU]
  · exact rules_free terminal initial seed S n hq hmodules _ rules hshape
  · intro a
    rw [FiniteReservoirModel.declared S n hq]
    exact Finset.singleton_nonempty _

end TuranUniversality.StructuralThree.FiniteReservoirLegality
