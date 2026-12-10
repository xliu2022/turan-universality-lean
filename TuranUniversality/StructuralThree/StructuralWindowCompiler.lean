module

public import TuranUniversality.StructuralThree.CausalWindowSemantics
public import TuranUniversality.StructuralThree.StructuralCausalRules

@[expose] public section

/-! # Ordinary finite forbidden families with supplied finite window tables

A list of finite H/V windows is added to the concrete causal grammar.
Each table constrains actual singleton master types. The compiled rooted
family has exactly this semantics and transfers to an ordinary finite
family. The tables are finite input data; no machine simulation theorem is
assumed or claimed by this compilation result.
-/

namespace TuranUniversality.StructuralThree.StructuralWindowCompiler

open DecodedGuardedPatterns StructuralPhysicalTypes RootedGraphSplit
  CausalWindowGrammar CausalWindowSemantics DecodedMatchingExtraction

universe u v w

/-- One finite table and its finite effective-arrow diagram. -/
structure Rule (Kind : Type u) where
  nodes : ℕ
  horizontal : ℕ
  vertical : ℕ
  shape : Window nodes horizontal vertical
  allowed : Finset (Fin nodes → Kind)

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)

def tableFamily (rules : List (Rule (Kind State terminal))) :
    Finset (Pattern (Kind State terminal) Block) :=
  rules.foldr (fun R L => CausalWindowGrammar.family (schema terminal initial) R.shape R.allowed ∪ L) ∅

def family (rules : List (Rule (Kind State terminal))) :
    Finset (Pattern (Kind State terminal) Block) :=
  StructuralCausalRules.family terminal initial seed ∪ tableFamily terminal initial rules

theorem tableFamily_positive (rules : List (Rule (Kind State terminal))) :
    ∀ Q ∈ tableFamily terminal initial rules, DecodedPositiveCertificates.Positive Q := by
  induction rules with
  | nil => simp [tableFamily]
  | cons R rules ih =>
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact family_positive (schema terminal initial) R.shape R.allowed Q hQ
    · exact ih Q hQ

theorem positive (rules : List (Rule (Kind State terminal)))
    (Q : Pattern (Kind State terminal) Block) (hQ : Q ∈ family terminal initial seed rules) :
    DecodedPositiveCertificates.Positive Q := by
  rcases Finset.mem_union.mp hQ with hQ | hQ
  · exact StructuralCausalRules.positive terminal initial seed Q hQ
  · exact tableFamily_positive terminal initial rules Q hQ

theorem table_subset (rules : List (Rule (Kind State terminal)))
    (R : Rule (Kind State terminal)) (hR : R ∈ rules) :
    CausalWindowGrammar.family (schema terminal initial) R.shape R.allowed ⊆
      tableFamily terminal initial rules := by
  induction rules with
  | nil => simp at hR
  | cons T rules ih =>
    rcases List.mem_cons.mp hR with rfl | hR
    · exact Finset.subset_union_left
    · exact (ih hR).trans Finset.subset_union_right

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]

def rootedFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) : Finset (RootedGraphPatterns.Packed Roots) :=
  RootedStrictComplete.rootedFamily P E (payload terminal) block (family terminal initial seed rules)

def ordinaryFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) : Finset (FiniteGraph 3) :=
  RootedStrictComplete.ordinaryFamily P E (payload terminal) block (family terminal initial seed rules)

theorem density_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) :
    familyTuranDensity (ordinaryFamily terminal initial seed P E block rules) =
      6 * sSup (RootedStrictComplete.weightedValues P E (payload terminal) block
        (family terminal initial seed rules)) :=
  RootedStrictComplete.density_eq P E (payload terminal) block _
    (positive terminal initial seed rules)

variable {Data : Type w} [DecidableEq Data]

theorem model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block rules) H ↔
      DecodedModelNormalization.IsModel P E (payload terminal) block
        (family terminal initial seed rules) (outer H) (inner H) (endpointData H) :=
  RootedStrictComplete.model_iff P E (payload terminal) block _ H
    (positive terminal initial seed rules)

theorem rules_of_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block rules) H) :
    Free E block (family terminal initial seed rules) (outer H) (inner H) :=
  ((model_iff terminal initial seed P E block rules H).mp hH).rules

/-- Every geometric cylinder theorem for the concrete causal grammar
applies to a graph avoiding this strengthened table family. -/
theorem causal_avoidance {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block rules) H) :
    RootedGraphPatterns.Free (StructuralCausalRules.rootedFamily terminal initial seed P E block) H := by
  have hm := (model_iff terminal initial seed P E block rules H).mp hH
  apply (StructuralCausalRules.model_iff terminal initial seed P E block H).mpr
  refine ⟨hm.endpoint, ?_, hm.code_legal⟩
  intro Q hQ
  exact hm.rules Q (Finset.mem_union_left _ hQ)

theorem window_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block rules) H)
    (R : Rule (Kind State terminal)) (hR : R ∈ rules) :
    Free E block (CausalWindowGrammar.family (schema terminal initial) R.shape R.allowed)
      (outer H) (inner H) := by
  intro Q hQ
  exact rules_of_free terminal initial seed P E block rules H hH Q
    (Finset.mem_union_right _ (table_subset terminal initial rules R hR hQ))

theorem window_law {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (rules : List (Rule (Kind State terminal))) (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block rules) H)
    (R : Rule (Kind State terminal)) (hR : R ∈ rules) :
    TableLaw E block (outer H) (schema terminal initial) R.shape R.allowed :=
  (free_family_iff E block (outer H) (inner H) _ R.shape R.allowed).mp
    (window_free terminal initial seed P E block rules H hH R hR)

end TuranUniversality.StructuralThree.StructuralWindowCompiler
