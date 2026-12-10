module

public import TuranUniversality.StructuralThree.ComputationalArrows
public import TuranUniversality.StructuralThree.StructuralPhysicalTypes

@[expose] public section

/-! # State-correct arrows for the actual physical sorts

The concrete schema has one master and horizontal port per state and an
output port only for a nonterminal state. The generated copy-error patterns
force the states on both unit copies to equal the source master state.
Thus an actual complete V certificate leaves a nonterminal master, uses
its two correctly copied ports, and enters a noninitial master. Initial
and terminal exclusions below follow from actual types and forbidden
patterns, not from separately supplied dynamical assumptions.
-/

namespace TuranUniversality.StructuralThree.PhysicalComputationalArrows

open DecodedGuardedPatterns DecodedMatchingCatalogue ComputationalArrows
  StructuralPhysicalTypes

universe u v w
variable {Roots : Type u} {Data : Type v} {State : Type w}
  [DecidableEq Roots] [DecidableEq Data] [Fintype State] [DecidableEq State]

theorem unitJ_state_eq (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    {c h : Data} {s t : State}
    (hc : GuardedRootCode.candidates E G c = {master terminal s})
    (hh : GuardedRootCode.candidates E G h = {horizontal terminal t})
    (hrel : Relation block G (some 0) c h) : s = t := by
  apply (mem_jCopies terminal s t).mp
  exact jCopies_of_relation E block G J (schema terminal initial) hfree
    (master_mem terminal s) (horizontal_mem terminal t) hc hh hrel

theorem unitK_state_eq (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    {c b : Data} {s : State} {t : Nonterminal State terminal}
    (hs : terminal s = false)
    (hc : GuardedRootCode.candidates E G c = {master terminal s})
    (hb : GuardedRootCode.candidates E G b = {output terminal t})
    (hrel : Relation block G (some 2) c b) : s = t.val := by
  apply (mem_kCopies terminal s t).mp
  exact kCopies_of_relation E block G J (schema terminal initial) hfree
    (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)
    (output_mem terminal t) hc hb hrel

/-- Jc records exactly same-state master/horizontal pairs among its typed
incidences; all states, including terminal states, are retained. -/
theorem unitJ_iff_same_state (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (c h : Data) :
    UnitJ E block G (schema terminal initial) c h ↔
      ∃ s : State, GuardedRootCode.candidates E G c = {master terminal s} ∧
        GuardedRootCode.candidates E G h = {horizontal terminal s} ∧
        Relation block G (some 0) c h := by
  constructor
  · rintro ⟨⟨k, hk, hc⟩, ⟨l, hl, hh⟩, hrel⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    have hst := unitJ_state_eq terminal initial E block G J hfree hc hh hrel
    subst t
    exact ⟨s, hc, hh, hrel⟩
  · rintro ⟨s, hc, hh, hrel⟩
    exact ⟨⟨master terminal s, master_mem terminal s, hc⟩,
      ⟨horizontal terminal s, horizontal_mem terminal s, hh⟩, hrel⟩

/-- Kc records exactly the source's own nonterminal output type. -/
theorem unitK_iff_same_nonterminal_state (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (c b : Data) :
    UnitK E block G (schema terminal initial) c b ↔
      ∃ s : Nonterminal State terminal,
        GuardedRootCode.candidates E G c = {master terminal s.val} ∧
        GuardedRootCode.candidates E G b = {output terminal s} ∧
        Relation block G (some 2) c b := by
  constructor
  · rintro ⟨⟨k, hk, hc⟩, ⟨l, hl, hb⟩, hrel⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    have hst := unitK_state_eq terminal initial E block G J hfree s.property hc hb hrel
    exact ⟨t, by simpa only [hst] using hc, hb, hrel⟩
  · rintro ⟨s, hc, hb, hrel⟩
    exact ⟨⟨master terminal s.val, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, hc⟩,
      ⟨output terminal s, output_mem terminal s, hb⟩, hrel⟩

/-- A terminal master is outside the prescribed Kc domain, independently
of any raw baseline incidence at a root belonging to the Kc block. -/
theorem terminal_not_unitK (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) {c b : Data} {s : State} (hs : terminal s = true)
    (hc : GuardedRootCode.candidates E G c = {master terminal s}) :
    ¬ UnitK E block G (schema terminal initial) c b := by
  rintro ⟨⟨k, hk, hck⟩, _, _⟩
  have hkind : master terminal s = k := Finset.singleton_inj.mp (hc.symm.trans hck)
  rw [← hkind] at hk
  exact terminal_no_output terminal s hs hk

theorem declared_time_center_iff (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (c : Data) :
    DeclaredIn E G (timeCenters terminal initial) c ↔
      ∃ s : State, initial s = false ∧
        GuardedRootCode.candidates E G c = {master terminal s} := by
  constructor
  · rintro ⟨k, hk, hc⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨s, (Finset.mem_filter.mp hs).2, hc⟩
  · rintro ⟨s, hs, hc⟩
    exact ⟨master terminal s, (master_mem_timeCenters terminal initial s).mpr hs, hc⟩

/-- Exact H semantics with the actual state copied to its horizontal port. -/
theorem horizontal_iff_state_certificate (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (A : Finset Data) (c d : Data) :
    Horizontal E block G (schema terminal initial) A c d ↔
      c ∈ A ∧ d ∈ A ∧ ∃ s t : State, ∃ h ∈ A,
        GuardedRootCode.candidates E G c = {master terminal s} ∧
        GuardedRootCode.candidates E G h = {horizontal terminal s} ∧
        GuardedRootCode.candidates E G d = {master terminal t} ∧
        Relation block G (some 0) c h ∧ Relation block G (some 1) h d := by
  constructor
  · rintro ⟨hc, hd, h, hh, hj, hr⟩
    obtain ⟨s, hcs, hhs, hj⟩ :=
      (unitJ_iff_same_state terminal initial E block G J hfree c h).mp hj
    obtain ⟨k, hk, hdt⟩ := hr.2.1
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨hc, hd, s, t, h, hh, hcs, hhs, hdt, hj, hr.2.2⟩
  · rintro ⟨hc, hd, s, t, h, hh, hcs, hhs, hdt, hj, hr⟩
    refine ⟨hc, hd, h, hh, ?_, ?_⟩
    · exact (unitJ_iff_same_state terminal initial E block G J hfree c h).mpr
        ⟨s, hcs, hhs, hj⟩
    · exact ⟨⟨horizontal terminal s, horizontal_mem terminal s, hhs⟩,
        ⟨master terminal t, master_mem terminal t, hdt⟩, hr⟩

/-- Exact V semantics: one nonterminal source state is copied to both
ports, all four edges are present, and the target state is noninitial. -/
theorem vertical_iff_state_certificate (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (A : Finset Data) (c d : Data) :
    Vertical E block G (schema terminal initial) A c d ↔
      c ∈ A ∧ d ∈ A ∧ ∃ s : Nonterminal State terminal, ∃ t : State,
        initial t = false ∧ ∃ h ∈ A, ∃ b ∈ A,
        GuardedRootCode.candidates E G c = {master terminal s.val} ∧
        GuardedRootCode.candidates E G h = {horizontal terminal s.val} ∧
        GuardedRootCode.candidates E G b = {output terminal s} ∧
        GuardedRootCode.candidates E G d = {master terminal t} ∧
        Relation block G (some 0) c h ∧ Relation block G (some 2) c b ∧
        Relation block G (some 3) d h ∧ Relation block G (some 3) d b := by
  constructor
  · rintro ⟨hc, hd, h, hh, b, hb, hj, hk, ht, hu⟩
    obtain ⟨s, hcs, hbs, hk⟩ :=
      (unitK_iff_same_nonterminal_state terminal initial E block G J hfree c b).mp hk
    obtain ⟨q, hcq, hhq, hj⟩ :=
      (unitJ_iff_same_state terminal initial E block G J hfree c h).mp hj
    have hqs : q = s.val := Sum.inl.inj (Finset.singleton_inj.mp (hcq.symm.trans hcs))
    subst q
    obtain ⟨t, hit, hdt⟩ := (declared_time_center_iff terminal initial E G d).mp ht.1
    exact ⟨hc, hd, s, t, hit, h, hh, b, hb, hcs, hhq, hbs, hdt, hj, hk, ht.2.2, hu.2.2⟩
  · rintro ⟨hc, hd, s, t, hit, h, hh, b, hb, hcs, hhs, hbs, hdt, hj, hk, ht, hu⟩
    refine ⟨hc, hd, h, hh, b, hb, ?_, ?_, ?_, ?_⟩
    · exact (unitJ_iff_same_state terminal initial E block G J hfree c h).mpr
        ⟨s.val, hcs, hhs, hj⟩
    · exact (unitK_iff_same_nonterminal_state terminal initial E block G J hfree c b).mpr
        ⟨s, hcs, hbs, hk⟩
    · exact ⟨⟨master terminal t, (master_mem_timeCenters terminal initial t).mpr hit, hdt⟩,
        ⟨horizontal terminal s.val,
          (horizontal_mem_timeHorizontals terminal s.val).mpr s.property, hhs⟩, ht⟩
    · exact ⟨⟨master terminal t, (master_mem_timeCenters terminal initial t).mpr hit, hdt⟩,
        ⟨output terminal s, output_mem terminal s, hbs⟩, hu⟩

theorem vertical_source_nonterminal (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (A : Finset Data) {c d : Data} (h : Vertical E block G (schema terminal initial) A c d) :
    ∃ s : State, terminal s = false ∧
      GuardedRootCode.candidates E G c = {master terminal s} := by
  obtain ⟨_, _, s, _, _, _, _, _, _, hc, _⟩ :=
    (vertical_iff_state_certificate terminal initial E block G J hfree A c d).mp h
  exact ⟨s.val, s.property, hc⟩

theorem vertical_target_noninitial (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (A : Finset Data)
    {c d : Data} (h : Vertical E block G (schema terminal initial) A c d) :
    ∃ s : State, initial s = false ∧
      GuardedRootCode.candidates E G d = {master terminal s} := by
  obtain ⟨_, _, _, _, _, _, _, _, ht, _⟩ := h
  exact (declared_time_center_iff terminal initial E G d).mp ht.1

/-- A terminal master has no complete outgoing time certificate. Its
horizontal incidences are still allowed by the declared domain. -/
theorem terminal_no_vertical (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3)
    (hfree : Free E block (ComputationalGrammar.catalogue (schema terminal initial)) G J)
    (A : Finset Data) {c d : Data} {s : State} (hs : terminal s = true)
    (hc : GuardedRootCode.candidates E G c = {master terminal s}) :
    ¬ Vertical E block G (schema terminal initial) A c d := by
  intro hv
  obtain ⟨t, ht, hct⟩ := vertical_source_nonterminal terminal initial E block G J hfree A hv
  have hst : s = t := Sum.inl.inj (Finset.singleton_inj.mp (hc.symm.trans hct))
  subst t
  simp [hs] at ht

/-- Initial masters have no incoming complete time certificate. -/
theorem initial_no_vertical_predecessor (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (A : Finset Data)
    {c d : Data} {s : State} (hs : initial s = true)
    (hd : GuardedRootCode.candidates E G d = {master terminal s}) :
    ¬ Vertical E block G (schema terminal initial) A c d := by
  intro hv
  obtain ⟨t, ht, hdt⟩ := vertical_target_noninitial terminal initial E block G A hv
  have hst : s = t := Sum.inl.inj (Finset.singleton_inj.mp (hd.symm.trans hdt))
  subst t
  simp [hs] at ht

/-- Terminal horizontal ports are retained in Jc/Rc but are never time leaves. -/
theorem terminal_horizontal_not_time_leaf (terminal initial : State → Bool)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) {c h : Data} {s : State} (hs : terminal s = true)
    (hh : GuardedRootCode.candidates E G h = {horizontal terminal s}) :
    ¬ TimeH E block G (schema terminal initial) c h := by
  rintro ⟨_, ⟨k, hk, hhk⟩, _⟩
  have hkind : horizontal terminal s = k := Finset.singleton_inj.mp (hh.symm.trans hhk)
  rw [← hkind] at hk
  have hfalse := (horizontal_mem_timeHorizontals terminal s).mp hk
  simp [hs] at hfalse

end TuranUniversality.StructuralThree.PhysicalComputationalArrows
