module

public import TuranUniversality.StructuralThree.DecodedRootChoices
public import TuranUniversality.StructuralThree.ActualTypeCertificates

@[expose] public section

/-! # Finite positive certificate expansion of decoded patterns

The compilable fragment excludes candidate-membership atoms. A declaration
is replaced by one of its actual bounded present-edge certificates; every
guard and relation has an independently chosen root. The remaining endpoint
conditions ask only for an actual inner edge. Source inequalities and root
block membership are checked when admitting a finite choice, not by testing
absence of edges in the target.

Under globally nonempty candidate codes, this expansion is equivalent to
the original decoded occurrence. Its realization is monotone under actual
outer and inner edge addition. These are rooted, two-edge-role certificates;
the full machine-specific catalogue and root elimination are separate steps.
-/

namespace TuranUniversality.StructuralThree.DecodedPositiveCertificates

open DecodedGuardedPatterns

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Kind] [DecidableEq Block]
  [Fintype Roots] [Fintype Kind]

/-- Candidate-membership tests are excluded from the positive fragment. -/
def Positive (P : Pattern Kind Block) : Prop :=
  ∀ a ∈ P.atoms, match a with
    | .candidate _ _ => False
    | _ => True

/-- Exactly the declarations actually present in the finite pattern. -/
def declaredPairs (P : Pattern Kind Block) : Finset (Fin P.count × Kind) :=
  Finset.univ.filter fun q => Atom.declared q.1 q.2 ∈ P.atoms

@[simp] theorem mem_declaredPairs (P : Pattern Kind Block) (q : Fin P.count × Kind) :
    q ∈ declaredPairs P ↔ Atom.declared q.1 q.2 ∈ P.atoms := by
  simp [declaredPairs]

abbrev Declaration (P : Pattern Kind Block) := ↥(declaredPairs P)

/-- One bounded certificate per actual declaration, without a default type. -/
abbrev DeclarationChoice (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block) :=
  (d : Declaration P) → {I // I ∈ ActualTypeCertificates.declarationCertificates E d.val.2}

/-- Independent root choices and independent declaration certificates. -/
abbrev Choice (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block) :=
  (DecodedRootChoices.Occurrence P → Roots) × DeclarationChoice E P

/-- All choices form an actual finite catalogue, including empty catalogues. -/
def choices (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block) :
    Finset (Choice E P) := Finset.univ

@[simp] theorem mem_choices (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block)
    (s : Choice E P) : s ∈ choices E P := Finset.mem_univ _

/-- The literal one-root edge at one guard or relation occurrence. -/
def RootEdgeAt (G : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (f : Fin P.count → Data) : DecodedRootChoices.Occurrence P → Roots → Prop
  | .inl q, i =>
      ({Sum.inl i, Sum.inr (f q.val.1), Sum.inr (f q.val.2)} :
        Finset (Roots ⊕ Data)) ∈ G.edges
  | .inr q, i => match q.val with
      | .relation _ a c =>
          ({Sum.inl i, Sum.inr (f a), Sum.inr (f c)} :
            Finset (Roots ⊕ Data)) ∈ G.edges
      | _ => False

/-- Static constraints on a choice ensure every compiled edge has three
distinct source vertices and every relation root has the required block. -/
def Admissible (block : Roots → Block) (P : Pattern Kind Block)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) : Prop :=
  (∀ q : ↥(DecodedRootChoices.relationAtoms P), match q.val with
    | .relation b a c => block (s.1 (.inr q)) = b ∧ a ≠ c
    | _ => False) ∧
  ∀ a c, Atom.distinct a c ∈ P.atoms → a ≠ c

/-- Keep exactly the finite choices satisfying the source-only constraints. -/
def admissibleChoices (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (P : Pattern Kind Block) : Finset (Choice E P) := by
  letI : DecidablePred (Admissible block P (E := E)) := fun s => by
    letI : DecidablePred (fun q : ↥(DecodedRootChoices.relationAtoms P) =>
        match q.val with
        | .relation b a c => block (s.1 (.inr q)) = b ∧ a ≠ c
        | _ => False) := fun q => by
      cases hval : q.val <;> simp only [hval] <;> infer_instance
    unfold Admissible
    infer_instance
  exact (choices E P).filter (Admissible block P)

@[simp] theorem mem_admissibleChoices (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (P : Pattern Kind Block) (s : Choice E P) :
    s ∈ admissibleChoices E block P ↔ Admissible block P s := by
  simp [admissibleChoices]

/-- Every target test is a present-edge requirement. The inner endpoint
certificate will later be given its own two private source positions. -/
def Realizes (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (f : Fin P.count → Data) {E : Kind → Finset (Finset Roots)} (s : Choice E P) : Prop :=
  (∀ o, RootEdgeAt G P f o (s.1 o)) ∧
  (∀ d : Declaration P, ActualTypeCertificates.Realized G (f d.val.1) (s.2 d).val) ∧
  ∀ a, Atom.endpoint a ∈ P.atoms → EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a))

omit [DecidableEq Kind] [DecidableEq Block] [Fintype Roots] [Fintype Kind] in
theorem coreGuarded_of_rootEdges (G : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) (f : Fin P.count → Data)
    (rho : DecodedRootChoices.Occurrence P → Roots)
    (h : ∀ o, RootEdgeAt G P f o (rho o)) : CoreGuarded G f := by
  intro a c hac
  let q : ↥(DecodedRootChoices.guardPairs P.count) :=
    ⟨(a, c), (DecodedRootChoices.mem_guardPairs (a, c)).mpr hac⟩
  exact ⟨rho (.inl q), h (.inl q)⟩

theorem Realizes.coreGuarded (G J : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) (f : Fin P.count → Data)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P) (h : Realizes G J P f s) :
    CoreGuarded G f := coreGuarded_of_rootEdges G P f s.1 h.1

/-- Edge addition preserves certificate realization without any code
legality premise, type declaration test or positive-weight hypothesis. -/
theorem Realizes.mono (G J H K : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) (f : Fin P.count → Data)
    {E : Kind → Finset (Finset Roots)} (s : Choice E P)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (h : Realizes G J P f s) : Realizes H K P f s := by
  refine ⟨?_, ?_, ?_⟩
  · intro o
    rcases o with q | q
    · exact hG (h.1 (.inl q))
    · have hq := h.1 (.inr q)
      cases hval : q.val <;> simp only [RootEdgeAt, hval] at hq ⊢
      exact hG hq
  · intro d
    exact ActualTypeCertificates.Realized.mono G H (f d.val.1) (s.2 d).val hG (h.2.1 d)
  · intro a ha
    exact EndpointPatternLegality.HasInnerEdge.of_edge_subset K J hJ (h.2.2 a ha)

/-- A decoded occurrence supplies independent roots, declaration
certificates and the static admissibility conditions. -/
theorem exists_choice_of_occurs (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (h : Occurs E block G J P) :
    ∃ s ∈ choices E P, Admissible block P s ∧
      ∃ f : Fin P.count → Data, Realizes G J P f s := by
  classical
  obtain ⟨f, rho, hrho, hatoms⟩ :=
    (DecodedRootChoices.occurs_iff_rootChoices E block G J P).mp h
  have hdecl : ∀ d : Declaration P,
      ∃ I ∈ ActualTypeCertificates.declarationCertificates E d.val.2,
        ActualTypeCertificates.Realized G (f d.val.1) I := by
    intro d
    apply ActualTypeCertificates.exists_declarationCertificate E G (f d.val.1) d.val.2
    exact hatoms (.declared d.val.1 d.val.2) ((mem_declaredPairs P d.val).mp d.property) rfl
  choose I hI hreal using hdecl
  let s : Choice E P := (rho, fun d => ⟨I d, hI d⟩)
  have hroots : ∀ o, RootEdgeAt G P f o (rho o) := by
    intro o
    rcases o with q | q
    · exact hrho (.inl q)
    · have hq := hrho (.inr q)
      cases hval : q.val <;>
        simp only [DecodedRootChoices.WitnessAt, DecodedRootChoices.AtomRootWitness, hval] at hq
      simpa only [RootEdgeAt, hval] using hq.2
  refine ⟨s, mem_choices E P s, ⟨?_, ?_⟩, f, hroots, ?_, ?_⟩
  · intro q
    have hq := hrho (.inr q)
    have hrel := (DecodedRootChoices.mem_relationAtoms P q.val).mp q.property
    cases hval : q.val with
    | candidate a k => simp [hval, DecodedRootChoices.isRelation] at hrel
    | declared a k => simp [hval, DecodedRootChoices.isRelation] at hrel
    | endpoint a => simp [hval, DecodedRootChoices.isRelation] at hrel
    | distinct a c => simp [hval, DecodedRootChoices.isRelation] at hrel
    | relation b a c =>
        change block (rho (.inr q)) = b ∧ a ≠ c
        have hq' : block (rho (.inr q)) = b ∧
            ({Sum.inl (rho (.inr q)), Sum.inr (f a), Sum.inr (f c)} :
              Finset (Roots ⊕ Data)) ∈ G.edges := by
          simpa [DecodedRootChoices.WitnessAt, DecodedRootChoices.AtomRootWitness, hval] using hq
        refine ⟨hq'.1, ?_⟩
        intro hac
        subst c
        exact RootShadow.adjacent_irrefl G (f a) ⟨rho (.inr q), hq'.2⟩
  · intro a c hac heq
    have hd := hatoms (.distinct a c) hac rfl
    exact hd (congrArg f heq)
  · intro d
    exact hreal d
  · intro a ha
    exact hatoms (.endpoint a) ha rfl

/-- In a globally legal code environment, the positive expansion implies
the complete original decoded occurrence. -/
theorem occurs_of_choice (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty)
    (s : Choice E P) (hadm : Admissible block P s)
    (f : Fin P.count → Data) (hreal : Realizes G J P f s) :
    Occurs E block G J P := by
  have hguard := hreal.coreGuarded G J P f s
  refine ⟨f, hguard, ?_⟩
  intro a ha
  cases a with
  | candidate a k => exact False.elim (hpositive (.candidate a k) ha)
  | declared a k =>
      let d : Declaration P := ⟨(a, k), (mem_declaredPairs P (a, k)).mpr ha⟩
      exact (ActualTypeCertificates.declared_iff_certificate E G (f a) k (hlegal (f a))).mpr
        ⟨(s.2 d).val, (s.2 d).property, hreal.2.1 d⟩
  | relation b a c =>
      let q : ↥(DecodedRootChoices.relationAtoms P) :=
        ⟨.relation b a c, (DecodedRootChoices.mem_relationAtoms P _).mpr ⟨ha, rfl⟩⟩
      exact ⟨s.1 (.inr q), (hadm.1 q).1, hreal.1 (.inr q)⟩
  | endpoint a => exact hreal.2.2 a ha
  | distinct a c => exact (hguard.injective G f).ne (hadm.2 a c ha)

/-- Exact finite expansion into rooted, edge-positive witnesses. -/
theorem occurs_iff_choices (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    Occurs E block G J P ↔
      ∃ s ∈ choices E P, Admissible block P s ∧
        ∃ f : Fin P.count → Data, Realizes G J P f s := by
  constructor
  · exact exists_choice_of_occurs E block G J P
  · rintro ⟨s, _, hs, f, hf⟩
    exact occurs_of_choice E block G J P hpositive hlegal s hs f hf

theorem occurs_iff_admissibleChoices (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block)
    (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) :
    Occurs E block G J P ↔
      ∃ s ∈ admissibleChoices E block P,
        ∃ f : Fin P.count → Data, Realizes G J P f s := by
  rw [occurs_iff_choices E block G J P hpositive hlegal]
  simp only [mem_choices, true_and, mem_admissibleChoices]

/-- A positive decoded failure can only persist under adding edges if the
larger graph remains code-legal; the latter premise is essential. -/
theorem occurs_mono_of_code_legal (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (G J H K : RGraph (Roots ⊕ Data) 3)
    (P : Pattern Kind Block) (hpositive : Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (h : Occurs E block G J P) : Occurs E block H K P := by
  obtain ⟨s, _, hs, f, hf⟩ := exists_choice_of_occurs E block G J P h
  exact occurs_of_choice E block H K P hpositive hlegal s hs f
    (hf.mono G J H K P f s hG hJ)

/-- Deleting outer and inner edges preserves the positive rule list inside
the code-legal ambient class. No vertex weights occur in this statement. -/
theorem free_of_subgraph (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J H K : RGraph (Roots ⊕ Data) 3)
    (hpositive : ∀ P ∈ L, Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (hfree : Free E block L H K) : Free E block L G J := by
  intro P hP h
  exact hfree P hP
    (occurs_mono_of_code_legal E block G J H K P (hpositive P hP) hlegal hG hJ h)

omit [Fintype Roots] in
/-- Deleting actual outer edges can only enlarge each candidate set, so a
globally legal code environment remains globally legal. -/
theorem code_legal_of_subgraph (E : Kind → Finset (Finset Roots))
    (G H : RGraph (Roots ⊕ Data) 3) (hG : G.edges ⊆ H.edges)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty) :
    ∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty := by
  intro a
  obtain ⟨k, hk⟩ := hlegal a
  refine ⟨k, ?_⟩
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  intro i j hij he
  exact hk i j hij (hG he)

/-- Both global code legality and the positive decoded rule list are
preserved by simultaneous outer- and inner-edge deletion. -/
theorem code_legal_and_free_of_subgraph (E : Kind → Finset (Finset Roots))
    (block : Roots → Block) (L : Finset (Pattern Kind Block))
    (G J H K : RGraph (Roots ⊕ Data) 3)
    (hpositive : ∀ P ∈ L, Positive P)
    (hlegal : ∀ a : Data, (GuardedRootCode.candidates E H a).Nonempty)
    (hG : G.edges ⊆ H.edges) (hJ : J.edges ⊆ K.edges)
    (hfree : Free E block L H K) :
    (∀ a : Data, (GuardedRootCode.candidates E G a).Nonempty) ∧ Free E block L G J :=
  ⟨code_legal_of_subgraph E G H hG hlegal,
    free_of_subgraph E block L G J H K hpositive hlegal hG hJ hfree⟩

/-- Exact number of independent root and bounded declaration choices. -/
theorem choices_card (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block) :
    (choices E P).card =
      Fintype.card Roots ^ Fintype.card (DecodedRootChoices.Occurrence P) *
        ∏ d : Declaration P, (ActualTypeCertificates.declarationCertificates E d.val.2).card := by
  simp only [choices, Finset.card_univ, Choice, DeclarationChoice,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_pi, Fintype.card_coe]

/-- There is at most one declaration occurrence per actual declared atom. -/
theorem declaration_card_le (P : Pattern Kind Block) :
    Fintype.card (Declaration P) ≤ P.atoms.card := by
  let f : Declaration P → ↥P.atoms := fun d =>
    ⟨.declared d.val.1 d.val.2, (mem_declaredPairs P d.val).mp d.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    change Atom.declared a.val.1 a.val.2 = Atom.declared b.val.1 b.val.2 at hval
    apply Subtype.ext
    exact Prod.ext (Atom.declared.inj hval).1 (Atom.declared.inj hval).2
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- A coarse explicit bound on the number of certificates for one type. -/
theorem declarationCertificates_card_le (E : Kind → Finset (Finset Roots)) (k : Kind) :
    (ActualTypeCertificates.declarationCertificates E k).card ≤
      2 ^ (Fintype.card Roots).choose 2 := by
  unfold ActualTypeCertificates.declarationCertificates
  calc
    _ ≤ ((Finset.univ.powersetCard 2 : Finset (Finset Roots)).powerset).card :=
      Finset.card_filter_le _ _
    _ = _ := by simp

/-- The finite witness catalogue has an explicit bound from only the root
count, the core order and the number of input atoms. Empty roots are allowed. -/
theorem choices_card_le (E : Kind → Finset (Finset Roots)) (P : Pattern Kind Block) :
    (choices E P).card ≤
      (max 1 (Fintype.card Roots)) ^ (P.count ^ 2 + P.atoms.card) *
        (2 ^ (Fintype.card Roots).choose 2) ^ P.atoms.card := by
  rw [choices_card]
  have hroot := DecodedRootChoices.choices_card_le (Roots := Roots) P
  rw [DecodedRootChoices.choices_card] at hroot
  apply Nat.mul_le_mul hroot
  calc
    _ ≤ ∏ _d : Declaration P, 2 ^ (Fintype.card Roots).choose 2 :=
      Finset.prod_le_prod fun d _ => declarationCertificates_card_le E d.val.2
    _ = (2 ^ (Fintype.card Roots).choose 2) ^ Fintype.card (Declaration P) := by simp
    _ ≤ _ := pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (declaration_card_le P)

end TuranUniversality.StructuralThree.DecodedPositiveCertificates
