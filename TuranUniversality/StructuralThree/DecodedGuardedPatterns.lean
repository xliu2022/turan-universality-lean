module

public import TuranUniversality.StructuralThree.GuardedRootCode
public import TuranUniversality.StructuralThree.EndpointPatternLegality

@[expose] public section

/-! # Finite rules on actual decoded types and root-block relations

A pattern has finitely many core data positions. Every distinct pair is
guarded by an actual root-shadow edge. Its atoms may require a candidate or a
declared type, a relation decoded by an existential root in its block, an
inner endpoint with private partners, or an explicit inequality.

Candidate membership is a semantic condition, not an edge-positive atom.
The relation primitive is the raw block-incidence union. Rules intended to
express the manuscript's typed relations must also impose the declared
domain types, as the concrete matching rules do.

The interpretation uses the actual edge sets. There is no external assigned
type for an ambiguous vertex. The finite pattern list is still a parameter;
this file does not claim the full machine-specific list has been compiled
into ordinary unlabelled forbidden hypergraphs.
-/

namespace TuranUniversality.StructuralThree.DecodedGuardedPatterns

universe u v w t

inductive Atom (Kind : Type w) (Block : Type t) (n : ℕ) where
  | candidate (a : Fin n) (k : Kind)
  | declared (a : Fin n) (k : Kind)
  | relation (b : Block) (a c : Fin n)
  | endpoint (a : Fin n)
  | distinct (a c : Fin n)
  deriving DecidableEq

structure Pattern (Kind : Type w) (Block : Type t) where
  count : ℕ
  atoms : Finset (Atom Kind Block count)

variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [DecidableEq Roots] [DecidableEq Data] [Fintype Kind] [DecidableEq Kind]

/-- Raw block incidence, before the declared-domain constraints of a rule. -/
def Relation (block : Roots → Block) (G : RGraph (Roots ⊕ Data) 3)
    (b : Block) (a c : Data) : Prop :=
  ∃ i : Roots, block i = b ∧
    ({Sum.inl i, Sum.inr a, Sum.inr c} : Finset (Roots ⊕ Data)) ∈ G.edges

def Holds {n : ℕ} (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (f : Fin n → Data) : Atom Kind Block n → Prop
  | .candidate a k => k ∈ GuardedRootCode.candidates E G (f a)
  | .declared a k => GuardedRootCode.candidates E G (f a) = {k}
  | .relation b a c => Relation block G b (f a) (f c)
  | .endpoint a => EndpointPatternLegality.HasInnerEdge J (Sum.inr (f a))
  | .distinct a c => f a ≠ f c

/-- Every pair in the entire expanded core is guarded, including all ports. -/
def CoreGuarded {n : ℕ} (G : RGraph (Roots ⊕ Data) 3) (f : Fin n → Data) : Prop :=
  ∀ a c : Fin n, a ≠ c → RootShadow.Adjacent G (f a) (f c)

def Occurs (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (P : Pattern Kind Block) : Prop :=
  ∃ f : Fin P.count → Data, CoreGuarded G f ∧ ∀ a ∈ P.atoms, Holds E block G J f a

def Free (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block)) (G J : RGraph (Roots ⊕ Data) 3) : Prop :=
  ∀ P ∈ L, ¬ Occurs E block G J P

/-- Fully guarded cores have distinct target vertices; no separate
injectivity assumption is hidden in the witness definition. -/
theorem CoreGuarded.injective {n : ℕ} (G : RGraph (Roots ⊕ Data) 3)
    (f : Fin n → Data) (h : CoreGuarded G f) : Function.Injective f := by
  intro a c hac
  by_contra hne
  have hadj := h a c hne
  rw [hac] at hadj
  exact RootShadow.adjacent_irrefl G (f c) hadj

/-- A guarded core uses at most one vertex of a shadow-independent set. -/
theorem CoreGuarded.at_most_one {n : ℕ} (G : RGraph (Roots ⊕ Data) 3)
    (f : Fin n → Data) (h : CoreGuarded G f) (U : Finset Data)
    (hind : ∀ a ∈ U, ∀ c ∈ U, a ≠ c → ¬ RootShadow.Adjacent G a c)
    (a c : Fin n) (ha : f a ∈ U) (hc : f c ∈ U) : a = c := by
  by_contra hne
  exact hind (f a) ha (f c) hc (h.injective G f |>.ne hne) (h a c hne)

/-- Equality of the actual semantic readouts preserves each finite atom. -/
theorem holds_congr {n : ℕ}
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G H J K : RGraph (Roots ⊕ Data) 3)
    (hcodes : ∀ a, GuardedRootCode.candidates E G a = GuardedRootCode.candidates E H a)
    (hrel : ∀ b a c, Relation block G b a c ↔ Relation block H b a c)
    (hend : ∀ a, EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ↔
      EndpointPatternLegality.HasInnerEdge K (Sum.inr a))
    (f : Fin n → Data) (a : Atom Kind Block n) :
    Holds E block G J f a ↔ Holds E block H K f a := by
  cases a with
  | candidate a k => simp only [Holds, hcodes]
  | declared a k => simp only [Holds, hcodes]
  | relation b a c => exact hrel b (f a) (f c)
  | endpoint a => exact hend (f a)
  | distinct a c => rfl

theorem occurs_congr
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G H J K : RGraph (Roots ⊕ Data) 3)
    (hcodes : ∀ a, GuardedRootCode.candidates E G a = GuardedRootCode.candidates E H a)
    (hrel : ∀ b a c, Relation block G b a c ↔ Relation block H b a c)
    (hshadow : ∀ a c, RootShadow.Adjacent G a c ↔ RootShadow.Adjacent H a c)
    (hend : ∀ a, EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ↔
      EndpointPatternLegality.HasInnerEdge K (Sum.inr a))
    (P : Pattern Kind Block) : Occurs E block G J P ↔ Occurs E block H K P := by
  constructor
  · rintro ⟨f, hf, hatoms⟩
    refine ⟨f, fun a c hac => (hshadow _ _).mp (hf a c hac), ?_⟩
    intro a ha
    exact (holds_congr E block G H J K hcodes hrel hend f a).mp (hatoms a ha)
  · rintro ⟨f, hf, hatoms⟩
    refine ⟨f, fun a c hac => (hshadow _ _).mpr (hf a c hac), ?_⟩
    intro a ha
    exact (holds_congr E block G H J K hcodes hrel hend f a).mpr (hatoms a ha)

theorem free_congr
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G H J K : RGraph (Roots ⊕ Data) 3)
    (hcodes : ∀ a, GuardedRootCode.candidates E G a = GuardedRootCode.candidates E H a)
    (hrel : ∀ b a c, Relation block G b a c ↔ Relation block H b a c)
    (hshadow : ∀ a c, RootShadow.Adjacent G a c ↔ RootShadow.Adjacent H a c)
    (hend : ∀ a, EndpointPatternLegality.HasInnerEdge J (Sum.inr a) ↔
      EndpointPatternLegality.HasInnerEdge K (Sum.inr a))
    (L : Finset (Pattern Kind Block)) : Free E block L G J ↔ Free E block L H K := by
  simp only [Free, occurs_congr E block G H J K hcodes hrel hshadow hend]

section Clone

variable [Fintype Roots] [Fintype Data]

def redirect (U : Finset Data) (picked a : Data) : Data := if a ∈ U then picked else a

theorem candidates_clone (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked a : Data) :
    GuardedRootCode.candidates E (GuardedRootClone.graph G U picked) a =
      GuardedRootCode.candidates E G (redirect U picked a) := by
  classical
  by_cases ha : a ∈ U
  · simpa [redirect, ha] using GuardedRootCode.candidateSets_cloned E G U picked a ha
  · have hedge (i j : Roots) (hij : i ≠ j) :
        ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈
          (GuardedRootClone.graph G U picked).edges ↔
        ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges := by
      rw [GuardedRootClone.mem_graph]
      simp [GuardedRootClone.collapse, ha, hij]
    ext k
    simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [GuardedRootCode.CodeCompatible, redirect, ite_eq_right ha]
    constructor
    · intro h i j hij he
      exact h i j hij ((hedge i j hij).mpr he)
    · intro h i j hij he
      exact h i j hij ((hedge i j hij).mp he)

theorem relation_clone_to_original (block : Roots → Block)
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (b : Block) (a c : Data)
    (h : Relation block (GuardedRootClone.graph G U picked) b a c) :
    Relation block G b (redirect U picked a) (redirect U picked c) := by
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, ?_⟩
  have hp := (GuardedRootClone.graph_hom G U picked) _ he
  simpa [GuardedRootClone.collapse, redirect] using hp

theorem shadow_clone_to_original
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked a c : Data)
    (h : RootShadow.Adjacent (GuardedRootClone.graph G U picked) a c) :
    RootShadow.Adjacent G (redirect U picked a) (redirect U picked c) := by
  obtain ⟨i, he⟩ := h
  refine ⟨i, ?_⟩
  have hp := (GuardedRootClone.graph_hom G U picked) _ he
  simpa [GuardedRootClone.collapse, redirect] using hp

theorem core_clone_to_original {n : ℕ}
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (f : Fin n → Data) (h : CoreGuarded (GuardedRootClone.graph G U picked) f) :
    CoreGuarded G (redirect U picked ∘ f) := by
  intro a c hac
  exact shadow_clone_to_original G U picked (f a) (f c) (h a c hac)

omit [Fintype Roots] [Fintype Data] in
/-- Endpoint certificates are replaced by an old edge through the selected
endpoint. The original inner graph and its private partners are retained. -/
theorem endpoint_redirect
    (J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked a : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : EndpointPatternLegality.HasInnerEdge J (Sum.inr picked))
    (ha : EndpointPatternLegality.HasInnerEdge J (Sum.inr a)) :
    EndpointPatternLegality.HasInnerEdge J (Sum.inr (redirect U picked a)) := by
  obtain ⟨e, he, hae⟩ := ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (hJ e he hae)
  have haU : a ∈ U := (Sum.inr.inj hba) ▸ hb
  simpa [redirect, haU] using hp

/-- The full guarded decoded witness transports to an old witness, including
declared types, independently chosen relation roots and private partners. -/
theorem occurs_clone_to_original
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : EndpointPatternLegality.HasInnerEdge J (Sum.inr picked))
    (P : Pattern Kind Block)
    (h : Occurs E block (GuardedRootClone.graph G U picked) J P) :
    Occurs E block G J P := by
  obtain ⟨f, hf, hatoms⟩ := h
  have hg := core_clone_to_original G U picked f hf
  refine ⟨redirect U picked ∘ f, hg, ?_⟩
  intro a ha
  have h := hatoms a ha
  cases a with
  | candidate a k =>
      change k ∈ GuardedRootCode.candidates E G (redirect U picked (f a))
      rw [← candidates_clone E G U picked (f a)]
      exact h
  | declared a k =>
      change GuardedRootCode.candidates E G (redirect U picked (f a)) = {k}
      rw [← candidates_clone E G U picked (f a)]
      exact h
  | relation b a c => exact relation_clone_to_original block G U picked b (f a) (f c) h
  | endpoint a => exact endpoint_redirect J U picked (f a) hJ hp h
  | distinct a c =>
      apply hg.injective G (redirect U picked ∘ f) |>.ne
      exact fun hac => h (congrArg f hac)

theorem free_clone
    (E : Kind → Finset (Finset Roots)) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : EndpointPatternLegality.HasInnerEdge J (Sum.inr picked))
    (hfree : Free E block L G J) :
    Free E block L (GuardedRootClone.graph G U picked) J := by
  intro P hP h
  exact hfree P hP (occurs_clone_to_original E block G J U picked hJ hp P h)

end Clone

end TuranUniversality.StructuralThree.DecodedGuardedPatterns
