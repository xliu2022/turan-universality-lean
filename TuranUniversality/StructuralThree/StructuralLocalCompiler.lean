module

public import TuranUniversality.StructuralThree.StructuralLocalGrammar
public import TuranUniversality.StructuralThree.RootedStrictComplete
public import TuranUniversality.StructuralThree.DecodedPhaseSystem
public import TuranUniversality.StructuralThree.ComputationalArrows

@[expose] public section

/-! # Actual graph compilation of the concrete local physical grammar

This compiles the generated elementary, computational and phase rules,
including global code legality and the inner hom-free condition. Source
inequalities are made explicit, so compatible role identifications do not
change the strict interpretation of the generated local catalogue.

The output is an actual finite ordinary family with an explicit order
bound and an exact density identity. The causal transition and input-prefix
rules, the rigid matching-code construction and the numerical supremum
identification are not asserted by this local compiler.
-/

namespace TuranUniversality.StructuralThree.StructuralLocalCompiler

open DecodedGuardedPatterns StructuralPhysicalTypes RootedGraphSplit
  DecodedMatchingExtraction

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]

def rootedFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    Finset (RootedGraphPatterns.Packed Roots) :=
  RootedStrictComplete.rootedFamily P E (payload terminal) block
    (StructuralLocalGrammar.family terminal initial seed)

def ordinaryFamily {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    Finset (FiniteGraph 3) :=
  RootedStrictComplete.ordinaryFamily P E (payload terminal) block
    (StructuralLocalGrammar.family terminal initial seed)

/-- Every rooted source has at most q + max(n,75) vertices. The constant
covers all local physical rules and their explicit positional inequalities. -/
theorem rooted_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (A : RootedGraphPatterns.Packed Roots) (hA : A ∈ rootedFamily terminal initial seed P E block) :
    RootedGraphPatterns.order A ≤ Fintype.card Roots + max n 75 := by
  simpa using RootedStrictComplete.rootedFamily_order_le P E (payload terminal) block
    (StructuralLocalGrammar.family terminal initial seed) 5 10
    (StructuralLocalGrammar.count_le terminal initial seed)
    (StructuralLocalGrammar.atoms_le terminal initial seed) A hA

theorem ordinary_order_le {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (A : FiniteGraph 3) (hA : A ∈ ordinaryFamily terminal initial seed P E block) :
    A.1 ≤ RootedCanonicalFamily.extensionOrder
      (OrdinaryRootElimination.witnessBound (Fintype.card Roots)
        (Fintype.card Roots + max n 75)) := by
  simpa using RootedCompleteCanonical.family_order_le P E (payload terminal) block
    (RootedStrictComplete.separated (StructuralLocalGrammar.family terminal initial seed)) 5 35
    (RootedStrictComplete.separated_count_le _ 5 (StructuralLocalGrammar.count_le terminal initial seed))
    (RootedStrictComplete.separated_atoms_le _ 5 10
      (StructuralLocalGrammar.count_le terminal initial seed)
      (StructuralLocalGrammar.atoms_le terminal initial seed)) A hA

theorem density_eq {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block) :
    familyTuranDensity (ordinaryFamily terminal initial seed P E block) =
      6 * sSup (RootedStrictComplete.weightedValues P E (payload terminal) block
        (StructuralLocalGrammar.family terminal initial seed)) :=
  RootedStrictComplete.density_eq P E (payload terminal) block _
    (StructuralLocalGrammar.positive terminal initial seed)

variable {Data : Type w} [DecidableEq Data]

/-- No external semantic legality assumptions remain after complete rooted avoidance. -/
theorem model_iff {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3) :
    RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H ↔
      DecodedModelNormalization.IsModel P E (payload terminal) block
        (StructuralLocalGrammar.family terminal initial seed)
        (outer H) (inner H) (endpointData H) :=
  RootedStrictComplete.model_iff P E (payload terminal) block _ H
    (StructuralLocalGrammar.positive terminal initial seed)

theorem rules_of_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    Free E block (StructuralLocalGrammar.family terminal initial seed) (outer H) (inner H) :=
  ((model_iff terminal initial seed P E block H).mp hH).rules

theorem computational_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    Free E block (ComputationalGrammar.catalogue (schema terminal initial)) (outer H) (inner H) :=
  ((StructuralLocalGrammar.free_iff terminal initial seed E block (outer H) (inner H)).mp
    (rules_of_free terminal initial seed P E block H hH)).1

theorem phase_free {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    Free E block (StructuralLocalGrammar.phaseRules terminal initial seed) (outer H) (inner H) :=
  ((StructuralLocalGrammar.free_iff terminal initial seed E block (outer H) (inner H)).mp
    (rules_of_free terminal initial seed P E block H hH)).2.1

theorem computational_laws {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H) :
    ComputationalSemantics.Laws E block (outer H) (schema terminal initial) :=
  (ComputationalSemantics.free_catalogue_iff E block (outer H) (inner H) _).mp
    (computational_free terminal initial seed P E block H hH)

/-- Three actual phase matchings, with opposite-type and anchor laws proved
from the complete graph catalogue on the selected covered support. -/
noncomputable def phaseSystem {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) : PhaseRelations.System Data :=
  DecodedPhaseSystem.system E block (outer H) (inner H) (payload terminal)
    (seeds terminal initial seed) (phase terminal) (some 4) (some 5) (some 6) S
    (payload_not_seeds terminal initial seed) (phase_not_seed_side terminal initial seed)
    (phase_free terminal initial seed P E block H hH) hcover

theorem mem_phase_payload {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) (p : Data) :
    p ∈ (phaseSystem terminal initial seed P E block H hH S hcover).payload ↔
      p ∈ S ∧ GuardedRootCode.candidates E (outer H) p = {payload terminal} :=
  mem_vertices_singleton E (outer H) (payload terminal) S p

/-- Both complete effective-arrow matchings are extracted from actual rooted avoidance. -/
noncomputable def horizontalMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) : Weighted.PartialMatching S S :=
  ComputationalArrows.horizontalMatching E block (outer H) (inner H) (schema terminal initial) S
    (computational_free terminal initial seed P E block H hH) hcover

noncomputable def verticalMatching {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
    (H : RGraph (Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
    (S : Finset Data) (hcover : Covered (outer H) S) : Weighted.PartialMatching S S :=
  ComputationalArrows.verticalMatching E block (outer H) (inner H) (schema terminal initial) S
    (computational_free terminal initial seed P E block H hH) hcover

end TuranUniversality.StructuralThree.StructuralLocalCompiler
