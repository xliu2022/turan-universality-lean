module

public import TuranUniversality.StructuralThree.ComputationalSemantics
public import TuranUniversality.StructuralThree.DecodedMatchingExtraction

@[expose] public section

/-! # Complete physical arrows extracted from the computational grammar

H is an actual Jc--Rc certificate. V uses both unit copies and both leaves
of one time star. On a root-shadow covered finite support, avoiding the
concrete computational catalogue proves both arrows are partial injections.
Forward and reverse coherence also identify the endpoints of the two
separately completed time routes. Every pair in the exported finite
matchings has exactly the stated physical certificate.
-/

namespace TuranUniversality.StructuralThree.ComputationalArrows

open DecodedGuardedPatterns DecodedMatchingCatalogue DecodedMatchingRules
  DecodedIdentifications DecodedMatchingExtraction ComputationalGrammar
  ComputationalSemantics Weighted

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Kind]

/-- A block-union incidence restricted to its actual declared domain pair. -/
def TypedRelation (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (sources targets : Finset Kind) (b : Block)
    (a c : Data) : Prop :=
  DeclaredIn E G sources a ∧ DeclaredIn E G targets c ∧ Relation block G b a c

abbrev UnitJ (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Data → Data → Prop :=
  TypedRelation E block G S.masters S.horizontals S.jc

abbrev SuccessorR (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Data → Data → Prop :=
  TypedRelation E block G S.horizontals S.masters S.rc

abbrev UnitK (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Data → Data → Prop :=
  TypedRelation E block G S.kSources S.outputs S.kc

abbrev TimeH (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Data → Data → Prop :=
  TypedRelation E block G S.timeCenters S.timeHorizontals S.time

abbrev TimeB (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) : Data → Data → Prop :=
  TypedRelation E block G S.timeCenters S.outputs S.time

/-- The whole horizontal certificate lies in the selected support. -/
def Horizontal (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (c d : Data) : Prop :=
  c ∈ A ∧ d ∈ A ∧ ∃ h ∈ A, UnitJ E block G S c h ∧ SuccessorR E block G S h d

/-- Both copied leaves and both time incidences must actually be present. -/
def Vertical (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (c d : Data) : Prop :=
  c ∈ A ∧ d ∈ A ∧ ∃ h ∈ A, ∃ b ∈ A,
    UnitJ E block G S c h ∧ UnitK E block G S c b ∧
    TimeH E block G S d h ∧ TimeB E block G S d b

def HorizontalTimeRoute (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (c d : Data) : Prop :=
  c ∈ A ∧ d ∈ A ∧ ∃ h ∈ A, UnitJ E block G S c h ∧ TimeH E block G S d h

def OutputTimeRoute (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (c d : Data) : Prop :=
  c ∈ A ∧ d ∈ A ∧ ∃ b ∈ A, UnitK E block G S c b ∧ TimeB E block G S d b

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Kind] in
theorem weakGuarded_of_covered (G : RGraph (Roots ⊕ Data) 3) (A : Finset Data)
    (hcover : Covered G A) {n : ℕ} (f : Fin n → Data) (hf : ∀ i, f i ∈ A) :
    WeakCoreGuarded G f := fun i j hij => hcover (f i) (hf i) (f j) (hf j) hij

/-- Every one of the ten capacities is obtained from the actual forbidden
family and full support coverage; no matching hypothesis is supplied. -/
theorem capacity_unique (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    (i : Fin 10) (a c d : Data) (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hta : DeclaredIn E G (capacitySpecs S i).sources a)
    (htc : DeclaredIn E G (capacitySpecs S i).targets c)
    (htd : DeclaredIn E G (capacitySpecs S i).targets d)
    (hac : Relation block G (capacitySpecs S i).block a c)
    (had : Relation block G (capacitySpecs S i).block a d) : c = d := by
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).capacity i
  apply hlaw ![a, c, d]
  · intro j
    fin_cases j
    · exact hta
    · exact htc
    · exact htd
  · apply weakGuarded_of_covered G A hcover
    intro j
    fin_cases j
    · exact ha
    · exact hc
    · exact hd
  · exact hac
  · exact had

theorem horizontal_right_unique (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hd : Horizontal E block G S A c d)
    (he : Horizontal E block G S A c e) : d = e := by
  obtain ⟨hc, hd, h, hh, hj, hr⟩ := hd
  obtain ⟨_, he, k, hk, hj', hr'⟩ := he
  have hhk : h = k := capacity_unique E block G J S A hfree hcover 0 c h k
    hc hh hk hj.1 hj.2.1 hj'.2.1 hj.2.2 hj'.2.2
  subst k
  exact capacity_unique E block G J S A hfree hcover 2 h d e
    hh hd he hr.1 hr.2.1 hr'.2.1 hr.2.2 hr'.2.2

theorem horizontal_left_unique (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hc : Horizontal E block G S A c e)
    (hd : Horizontal E block G S A d e) : c = d := by
  obtain ⟨hc, he, h, hh, hj, hr⟩ := hc
  obtain ⟨hd, _, k, hk, hj', hr'⟩ := hd
  have hhk : h = k := capacity_unique E block G J S A hfree hcover 3 e h k
    he hh hk hr.2.1 hr.1 hr'.1
    (relation_symm block G S.rc hr.2.2) (relation_symm block G S.rc hr'.2.2)
  subst k
  exact capacity_unique E block G J S A hfree hcover 1 h c d
    hh hc hd hj.2.1 hj.1 hj'.1
    (relation_symm block G S.jc hj.2.2) (relation_symm block G S.jc hj'.2.2)

omit [DecidableEq Block] in
/-- The four-edge V certificate is exactly the conjunction of its two
physical unit-to-center routes, with the same source and target. -/
theorem vertical_iff_routes (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data) (c d : Data) :
    Vertical E block G S A c d ↔
      HorizontalTimeRoute E block G S A c d ∧ OutputTimeRoute E block G S A c d := by
  constructor
  · rintro ⟨hc, hd, h, hh, b, hb, hj, hk, ht, hu⟩
    exact ⟨⟨hc, hd, h, hh, hj, ht⟩, ⟨hc, hd, b, hb, hk, hu⟩⟩
  · rintro ⟨⟨hc, hd, h, hh, hj, ht⟩, ⟨_, _, b, hb, hk, hu⟩⟩
    exact ⟨hc, hd, h, hh, b, hb, hj, hk, ht, hu⟩

theorem vertical_right_unique (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hd : Vertical E block G S A c d)
    (he : Vertical E block G S A c e) : d = e := by
  obtain ⟨hc, hd, h, hh, _, _, hj, _, ht, _⟩ := hd
  obtain ⟨_, he, k, hk, _, _, hj', _, ht', _⟩ := he
  have hhk : h = k := capacity_unique E block G J S A hfree hcover 0 c h k
    hc hh hk hj.1 hj.2.1 hj'.2.1 hj.2.2 hj'.2.2
  subst k
  exact capacity_unique E block G J S A hfree hcover 7 h d e
    hh hd he ht.2.1 ht.1 ht'.1
    (relation_symm block G S.time ht.2.2) (relation_symm block G S.time ht'.2.2)

theorem vertical_left_unique (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hc : Vertical E block G S A c e)
    (hd : Vertical E block G S A d e) : c = d := by
  obtain ⟨hc, he, h, hh, _, _, hj, _, ht, _⟩ := hc
  obtain ⟨hd, _, k, hk, _, _, hj', _, ht', _⟩ := hd
  have hhk : h = k := capacity_unique E block G J S A hfree hcover 6 e h k
    he hh hk ht.1 ht.2.1 ht'.2.1 ht.2.2 ht'.2.2
  subst k
  exact capacity_unique E block G J S A hfree hcover 1 h c d
    hh hc hd hj.2.1 hj.1 hj'.1
    (relation_symm block G S.jc hj.2.2) (relation_symm block G S.jc hj'.2.2)

/-- Forward coherence identifies the centers of the two independently
completed time routes attached to one source. -/
theorem routes_same_target (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hh : HorizontalTimeRoute E block G S A c d)
    (hb : OutputTimeRoute E block G S A c e) : d = e := by
  obtain ⟨hc, hd, h, hh, hj, ht⟩ := hh
  obtain ⟨_, he, b, hb, hk, hu⟩ := hb
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).forward
  apply hlaw ![c, h, b, d, e]
  · intro i
    fin_cases i
    · exact hk.1
    · exact ht.2.1
    · exact hk.2.1
    · exact ht.1
    · exact hu.1
  · apply weakGuarded_of_covered G A hcover
    intro i
    fin_cases i
    · exact hc
    · exact hh
    · exact hb
    · exact hd
    · exact he
  · exact hj.2.2
  · exact hk.2.2
  · exact ht.2.2
  · exact hu.2.2

/-- Reverse coherence identifies the unit sources of a center's two
independently attached leaves. -/
theorem routes_same_source (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    {c d e : Data} (hh : HorizontalTimeRoute E block G S A c e)
    (hb : OutputTimeRoute E block G S A d e) : c = d := by
  obtain ⟨hc, he, h, hh, hj, ht⟩ := hh
  obtain ⟨hd, _, b, hb, hk, hu⟩ := hb
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).reverse
  apply hlaw ![c, d, h, b, e]
  · intro i
    fin_cases i
    · exact hj.1
    · exact hk.1
    · exact ht.2.1
    · exact hk.2.1
    · exact ht.1
  · apply weakGuarded_of_covered G A hcover
    intro i
    fin_cases i
    · exact hc
    · exact hd
    · exact hh
    · exact hb
    · exact he
  · exact hj.2.2
  · exact hk.2.2
  · exact ht.2.2
  · exact hu.2.2

/-- Having both time routes at a source already produces a complete V
certificate: the finite coherence rule supplies the common endpoint. -/
theorem exists_vertical_iff_routes (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    (c : Data) :
    (∃ d, Vertical E block G S A c d) ↔
      (∃ d, HorizontalTimeRoute E block G S A c d) ∧
      (∃ e, OutputTimeRoute E block G S A c e) := by
  constructor
  · rintro ⟨d, hv⟩
    have h := (vertical_iff_routes E block G S A c d).mp hv
    exact ⟨⟨d, h.1⟩, ⟨d, h.2⟩⟩
  · rintro ⟨⟨d, hh⟩, ⟨e, hb⟩⟩
    have hde := routes_same_target E block G J S A hfree hcover hh hb
    subst e
    exact ⟨d, (vertical_iff_routes E block G S A c d).mpr ⟨hh, hb⟩⟩

theorem exists_vertical_predecessor_iff_routes
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A)
    (e : Data) :
    (∃ c, Vertical E block G S A c e) ↔
      (∃ c, HorizontalTimeRoute E block G S A c e) ∧
      (∃ d, OutputTimeRoute E block G S A d e) := by
  constructor
  · rintro ⟨c, hv⟩
    have h := (vertical_iff_routes E block G S A c e).mp hv
    exact ⟨⟨c, h.1⟩, ⟨c, h.2⟩⟩
  · rintro ⟨⟨c, hh⟩, ⟨d, hb⟩⟩
    have hcd := routes_same_source E block G J S A hfree hcover hh hb
    subst d
    exact ⟨c, (vertical_iff_routes E block G S A c e).mpr ⟨hh, hb⟩⟩

/-- The literal copy law extracted from an actual Jc incidence. -/
theorem jCopies_of_relation (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    {a c : Data} {k l : Kind} (hk : k ∈ S.masters) (hl : l ∈ S.horizontals)
    (ha : GuardedRootCode.candidates E G a = {k})
    (hc : GuardedRootCode.candidates E G c = {l})
    (hrel : Relation block G S.jc a c) : (k, l) ∈ S.jCopies := by
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).copyJ
  apply hlaw ![k, l] _ ![a, c] _ hrel
  · apply (mem_assignments _ _).mpr
    intro i
    fin_cases i
    · exact hk
    · exact hl
  · intro i
    fin_cases i
    · exact ha
    · exact hc

theorem kCopies_of_relation (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    {a c : Data} {k l : Kind} (hk : k ∈ S.kSources) (hl : l ∈ S.outputs)
    (ha : GuardedRootCode.candidates E G a = {k})
    (hc : GuardedRootCode.candidates E G c = {l})
    (hrel : Relation block G S.kc a c) : (k, l) ∈ S.kCopies := by
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).copyK
  apply hlaw ![k, l] _ ![a, c] _ hrel
  · apply (mem_assignments _ _).mpr
    intro i
    fin_cases i
    · exact hk
    · exact hl
  · intro i
    fin_cases i
    · exact ha
    · exact hc

/-- Actual common-star leaves never have a time-block incidence. The three
present relations themselves supply all guards needed to detect a violation. -/
theorem leaf_pair_not_time (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    {c h b : Data} (hh : TimeH E block G S c h) (hb : TimeB E block G S c b) :
    ¬ Relation block G S.time h b := by
  have hlaw := ((free_catalogue_iff E block G J S).mp hfree).leafPair
  apply hlaw ![c, h, b] _ hh.2.2 hb.2.2
  intro i
  fin_cases i
  · exact hh.1
  · exact hh.2.1
  · exact hb.2.1

/-- The finite set of endpoint pairs, with no freely chosen successor. -/
noncomputable def arrowPairs (A : Finset Data) (R : Data → Data → Prop) :
    Finset (Data × Data) := by
  classical
  exact (A ×ˢ A).filter (fun p => R p.1 p.2)

omit [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block] [Fintype Kind] in
@[simp] theorem mem_arrowPairs (A : Finset Data) (R : Data → Data → Prop) (p : Data × Data) :
    p ∈ arrowPairs A R ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ R p.1 p.2 := by
  classical
  simp [arrowPairs, and_assoc]

omit [DecidableEq Roots] [DecidableEq Kind] [DecidableEq Block] [Fintype Kind] in
/-- Assemble a finite partial matching from its proved two-sided uniqueness. -/
noncomputable def matchingOfRelation (A : Finset Data) (R : Data → Data → Prop)
    (hleft : ∀ a c d, R a c → R a d → c = d)
    (hright : ∀ a c d, R a d → R c d → a = c) : PartialMatching A A where
  pairs := arrowPairs A R
  left_mem := fun p hp => ((mem_arrowPairs A R p).mp hp).1
  right_mem := fun p hp => ((mem_arrowPairs A R p).mp hp).2.1
  left_injective := by
    intro p hp q hq heq
    apply Prod.ext heq
    exact hleft p.1 p.2 q.2 ((mem_arrowPairs A R p).mp hp).2.2
      (heq ▸ ((mem_arrowPairs A R q).mp hq).2.2)
  right_injective := by
    intro p hp q hq heq
    apply Prod.ext _ heq
    exact hright p.1 q.1 p.2 ((mem_arrowPairs A R p).mp hp).2.2
      (heq ▸ ((mem_arrowPairs A R q).mp hq).2.2)

/-- Actual complete H certificates form a finite partial injection. -/
noncomputable def horizontalMatching (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A) :
    PartialMatching A A :=
  matchingOfRelation A (Horizontal E block G S A)
    (fun _ _ _ => horizontal_right_unique E block G J S A hfree hcover)
    (fun _ _ _ => horizontal_left_unique E block G J S A hfree hcover)

/-- Actual complete four-edge V certificates form a finite partial injection. -/
noncomputable def verticalMatching (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J) (hcover : Covered G A) :
    PartialMatching A A :=
  matchingOfRelation A (Vertical E block G S A)
    (fun _ _ _ => vertical_right_unique E block G J S A hfree hcover)
    (fun _ _ _ => vertical_left_unique E block G J S A hfree hcover)

@[simp] theorem mem_horizontalMatching (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (A : Finset Data) (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    (hcover : Covered G A) (c d : Data) :
    (c, d) ∈ (horizontalMatching E block G J S A hfree hcover).pairs ↔
      Horizontal E block G S A c d := by
  change (c, d) ∈ arrowPairs A (Horizontal E block G S A) ↔ _
  rw [mem_arrowPairs]
  exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩

@[simp] theorem mem_verticalMatching (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block)
    (A : Finset Data) (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    (hcover : Covered G A) (c d : Data) :
    (c, d) ∈ (verticalMatching E block G J S A hfree hcover).pairs ↔
      Vertical E block G S A c d := by
  change (c, d) ∈ arrowPairs A (Vertical E block G S A) ↔ _
  rw [mem_arrowPairs]
  exact ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩

section Reduced

variable [Fintype Data]

/-- The canonical reduced positive support automatically supplies every
pair guard needed by the concrete extraction. -/
theorem complete_arrows_unique_of_reduced
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (S : Schema Kind Block) (A : Finset Data)
    (x : Roots ⊕ Data → ℝ)
    (hfree : Free E block (ComputationalGrammar.catalogue S) G J)
    (houter : RootShadow.IsOuter G)
    (hred : FiniteDecoratedReduction.Reduced G RootedRandomReduction.dataVertices x)
    (hpos : ∀ a ∈ A, 0 < x (Sum.inr a)) :
    (∀ c d e, Horizontal E block G S A c d → Horizontal E block G S A c e → d = e) ∧
    (∀ c d e, Horizontal E block G S A c e → Horizontal E block G S A d e → c = d) ∧
    (∀ c d e, Vertical E block G S A c d → Vertical E block G S A c e → d = e) ∧
    (∀ c d e, Vertical E block G S A c e → Vertical E block G S A d e → c = d) := by
  have hcover := covered_of_reduced G x A houter hred hpos
  exact ⟨fun _ _ _ => horizontal_right_unique E block G J S A hfree hcover,
    fun _ _ _ => horizontal_left_unique E block G J S A hfree hcover,
    fun _ _ _ => vertical_right_unique E block G J S A hfree hcover,
    fun _ _ _ => vertical_left_unique E block G J S A hfree hcover⟩

end Reduced

end TuranUniversality.StructuralThree.ComputationalArrows
