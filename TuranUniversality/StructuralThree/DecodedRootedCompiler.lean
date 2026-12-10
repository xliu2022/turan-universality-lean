module

public import TuranUniversality.StructuralThree.DecodedPositiveCertificates
public import TuranUniversality.StructuralThree.RootedPositivePatterns

@[expose] public section

/-! # Compile finite decoded certificates into actual rooted patterns

Each admitted choice determines actual outer edges on the core positions.
Private inner partners are supplied by `RootedPositivePatterns`. The result
is a finite family of two-color rooted three-graphs, with an exact occurrence
equivalence in the globally code-legal, data-only-inner ambient class.

Named roots still have to be fixed by the homomorphism and outer/inner edge
roles remain distinguished. Ordinary unlabelled root elimination and the
machine-specific list of input rules are separate tasks.
-/

namespace TuranUniversality.StructuralThree.DecodedRootedCompiler

open DecodedGuardedPatterns DecodedPositiveCertificates

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Roots] [Fintype Kind]

/-- Literal root edges before inserting any actual target vertices. -/
def rootEdge (P : Pattern Kind Block) (rho : DecodedRootChoices.Occurrence P → Roots) :
    DecodedRootChoices.Occurrence P → Finset (Roots ⊕ Fin P.count)
  | .inl q => {Sum.inl (rho (.inl q)), Sum.inr q.val.1, Sum.inr q.val.2}
  | .inr q => match q.val with
      | .relation _ a c => {Sum.inl (rho (.inr q)), Sum.inr a, Sum.inr c}
      | _ => ∅

theorem rootEdge_card (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s)
    (o : DecodedRootChoices.Occurrence P) : (rootEdge P s.1 o).card = 3 := by
  rcases o with q | q
  · have hne := (DecodedRootChoices.mem_guardPairs q.val).mp q.property
    simp [rootEdge, hne]
  · have hq := h.1 q
    cases heq : q.val with
    | relation b a c =>
        simp only [heq] at hq
        simp [rootEdge, heq, hq.2]
    | candidate a k => simp [heq] at hq
    | declared a k => simp [heq] at hq
    | endpoint a => simp [heq] at hq
    | distinct a c => simp [heq] at hq

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Roots] [Fintype Kind] in
/-- The image of a compiled root edge is exactly its old positive test. -/
theorem rootEdge_image_iff (G : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (f : Fin P.count → Data) (rho : DecodedRootChoices.Occurrence P → Roots)
    (o : DecodedRootChoices.Occurrence P) :
    (rootEdge P rho o).image (Sum.map id f) ∈ G.edges ↔ RootEdgeAt G P f o (rho o) := by
  rcases o with q | q
  · simp [rootEdge, RootEdgeAt]
  · have hrel := (DecodedRootChoices.mem_relationAtoms P q.val).mp q.property
    cases heq : q.val with
    | relation b a c => simp [rootEdge, RootEdgeAt, heq]
    | candidate a k => simp [heq, DecodedRootChoices.isRelation] at hrel
    | declared a k => simp [heq, DecodedRootChoices.isRelation] at hrel
    | endpoint a => simp [heq, DecodedRootChoices.isRelation] at hrel
    | distinct a c => simp [heq, DecodedRootChoices.isRelation] at hrel

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Roots] [Fintype Kind] in
theorem root_mem_rootEdge (P : Pattern Kind Block)
    (rho : DecodedRootChoices.Occurrence P → Roots) (o : DecodedRootChoices.Occurrence P) :
    Sum.inl (rho o) ∈ rootEdge P rho o := by
  rcases o with q | q
  · simp [rootEdge]
  · have hrel := (DecodedRootChoices.mem_relationAtoms P q.val).mp q.property
    cases heq : q.val with
    | relation b a c => simp [rootEdge, heq]
    | candidate a k => simp [heq, DecodedRootChoices.isRelation] at hrel
    | declared a k => simp [heq, DecodedRootChoices.isRelation] at hrel
    | endpoint a => simp [heq, DecodedRootChoices.isRelation] at hrel
    | distinct a c => simp [heq, DecodedRootChoices.isRelation] at hrel

/-- Actual outer three-graph, combining guard/relation and declaration edges. -/
def outerGraph (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s) :
    RGraph (Roots ⊕ Fin P.count) 3 where
  edges := (Finset.univ.image (rootEdge P s.1)) ∪
    Finset.univ.biUnion (fun d : Declaration P =>
      (s.2 d).val.image (fun p => p.disjSum ({d.val.1} : Finset (Fin P.count))))
  uniform e he := by
    rcases Finset.mem_union.mp he with hr | hc
    · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hr
      exact rootEdge_card block P s h o
    · obtain ⟨d, _, hde⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hde
      have hpairs := ((ActualTypeCertificates.mem_declarationCertificates E d.val.2 _).mp
        (s.2 d).property).1 hp
      have hcard := (Finset.mem_powersetCard.mp hpairs).2
      simp [hcard]

/-- Every compiled outer edge contains an actual named root. -/
theorem outerGraph_isOuter (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s) :
    RootShadow.IsOuter (outerGraph block P s h) := by
  intro e he
  rcases Finset.mem_union.mp he with hr | hc
  · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨s.1 o, root_mem_rootEdge P s.1 o⟩
  · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hpairs := ((ActualTypeCertificates.mem_declarationCertificates E d.val.2 _).mp
      (s.2 d).property).1 hp
    have hcard := (Finset.mem_powersetCard.mp hpairs).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
    exact ⟨i, by simpa using hi⟩

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Roots] [Fintype Kind] in
theorem declarationEdge_image (P : Pattern Kind Block) (f : Fin P.count → Data)
    (p : Finset Roots) (a : Fin P.count) :
    (p.disjSum ({a} : Finset (Fin P.count))).image (Sum.map id f) =
      p.disjSum ({f a} : Finset Data) := by
  ext v
  cases v <;> simp [eq_comm]

theorem outer_hom_iff (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) {E : Kind → Finset (Finset Roots)}
    (s : Choice E P) (h : Admissible block P s) (f : Fin P.count → Data) :
    (outerGraph block P s h).IsHom G (Sum.map id f) ↔
      (∀ o, RootEdgeAt G P f o (s.1 o)) ∧
      ∀ d : Declaration P, ActualTypeCertificates.Realized G (f d.val.1) (s.2 d).val := by
  constructor
  · intro hh
    constructor
    · intro o
      apply (rootEdge_image_iff G P f s.1 o).mp
      apply hh
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨o, Finset.mem_univ o, rfl⟩)
    · intro d
      apply (ActualTypeCertificates.realized_iff_edges G (f d.val.1) (s.2 d).val).mpr
      intro p hp
      rw [← declarationEdge_image P f p d.val.1]
      apply hh
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
        Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · rintro ⟨hr, hc⟩ e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp he
      exact (rootEdge_image_iff G P f s.1 o).mpr (hr o)
    · obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      rw [declarationEdge_image]
      exact (ActualTypeCertificates.realized_iff_edges G (f d.val.1) (s.2 d).val).mp (hc d) p hp

/-- Core positions that need private inner partners. -/
def endpointPositions (P : Pattern Kind Block) : Finset (Fin P.count) :=
  Finset.univ.filter fun a => Atom.endpoint a ∈ P.atoms

omit [Fintype Kind] in
@[simp] theorem mem_endpointPositions (P : Pattern Kind Block) (a : Fin P.count) :
    a ∈ endpointPositions P ↔ Atom.endpoint a ∈ P.atoms := by
  simp [endpointPositions]

/-- The concrete finite rooted pattern for one admissible certificate choice. -/
def compile (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s) :
    RootedPositivePatterns.Pattern Roots (Fin P.count) where
  outer := outerGraph block P s h
  endpoints := endpointPositions P

theorem compile_realizes_iff (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (P : Pattern Kind Block) {E : Kind → Finset (Finset Roots)}
    (s : Choice E P) (h : Admissible block P s) :
    (compile block P s h).Realizes G J ↔
      ∃ f : Fin P.count → Data, DecodedPositiveCertificates.Realizes G J P f s := by
  rw [RootedPositivePatterns.Pattern.realizes_iff _ G J hJ]
  change (∃ f, (outerGraph block P s h).IsHom G (Sum.map id f) ∧
    ∀ a ∈ endpointPositions P, EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a))) ↔ _
  simp only [outer_hom_iff, mem_endpointPositions, DecodedPositiveCertificates.Realizes,
    and_assoc]

/-- An actual finite family of concrete rooted two-color three-graphs. -/
def family (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) : Finset (RootedPositivePatterns.Pattern Roots (Fin P.count)) :=
  (admissibleChoices E block P).attach.image
    (fun s => compile block P s.val ((mem_admissibleChoices E block P s.val).mp s.property))

/-- Complete compilation for every positive decoded pattern in a code-legal
ambient model with data-only inner edges. -/
theorem occurs_iff_family (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (hJ : RootedPositivePatterns.DataOnly J)
    (P : Pattern Kind Block) (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    Occurs E block G J P ↔ ∃ A ∈ family E block P, A.Realizes G J := by
  rw [occurs_iff_choices E block G J P hpositive hlegal]
  constructor
  · rintro ⟨s, _, hs, f, hf⟩
    refine ⟨compile block P s hs, ?_, (compile_realizes_iff block G J hJ P s hs).mpr ⟨f, hf⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨s, (mem_admissibleChoices E block P s).mpr hs⟩, Finset.mem_attach _ _, ?_⟩
    rfl
  · rintro ⟨A, hA, hreal⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
    exact ⟨s.val, mem_choices E P s.val,
      (mem_admissibleChoices E block P s.val).mp s.property,
      (compile_realizes_iff block G J hJ P s.val _).mp hreal⟩

theorem family_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) : (family E block P).card ≤ (choices E P).card := by
  calc
    _ ≤ ((admissibleChoices E block P).attach).card := Finset.card_image_le
    _ = (admissibleChoices E block P).card := Finset.card_attach
    _ ≤ _ := Finset.card_le_card (fun s _ => mem_choices E P s)

omit [Fintype Kind] in
theorem endpointPositions_card_le (P : Pattern Kind Block) :
    (endpointPositions P).card ≤ P.atoms.card := by
  apply Finset.card_le_card_of_injOn (fun a => Atom.endpoint a)
  · intro a ha
    exact (mem_endpointPositions P a).mp ha
  · intro a _ b _ h
    exact Atom.endpoint.inj h

theorem compile_vertex_card (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s) :
    Fintype.card (Roots ⊕ (compile block P s h).DataSlots) =
      Fintype.card Roots + P.count + 2 * (endpointPositions P).card := by
  rw [RootedPositivePatterns.Pattern.vertex_card]
  simp only [Fintype.card_fin, compile]

/-- Source order is bounded independently of every target graph and weight. -/
theorem compile_vertex_card_le (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Admissible block P s) :
    Fintype.card (Roots ⊕ (compile block P s h).DataSlots) ≤
      Fintype.card Roots + P.count + 2 * P.atoms.card := by
  rw [compile_vertex_card]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (endpointPositions_card_le P)) _

/-- Every actual member of the finite compiler output satisfies the same
source-order bound, without retaining its certificate-choice index. -/
theorem family_vertex_card_le (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) {A : RootedPositivePatterns.Pattern Roots (Fin P.count)}
    (hA : A ∈ family E block P) :
    Fintype.card (Roots ⊕ A.DataSlots) ≤ Fintype.card Roots + P.count + 2 * P.atoms.card := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
  exact compile_vertex_card_le block P s.val
    ((mem_admissibleChoices E block P s.val).mp s.property)

theorem family_outer_isOuter (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) {A : RootedPositivePatterns.Pattern Roots (Fin P.count)}
    (hA : A ∈ family E block P) : RootShadow.IsOuter A.outer := by
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
  exact outerGraph_isOuter block P s.val
    ((mem_admissibleChoices E block P s.val).mp s.property)

end TuranUniversality.StructuralThree.DecodedRootedCompiler
