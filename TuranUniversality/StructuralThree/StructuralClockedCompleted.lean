module

public import TuranUniversality.StructuralThree.StructuralClockedLabeling
public import TuranUniversality.StructuralThree.StructuralCylinderDefect
public import TuranUniversality.StructuralThree.CoreReservoirComparison
public import TuranUniversality.StructuralThree.StructuralDecoratedCylinder

/-!
# The original decorated score is bounded by its actual completed core

Every retained core coordinate is an actual, distinct original vertex.
All exterior mass is transferred to the reservoir of its original
declared type.  The selected phase is forced by the original phase
incidences, and its seven defects are actual defect summands.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedCompleted

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralClockedMachineSemantics StructuralClockedHistory
  StructuralActualScore Weighted

universe u v w z
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [Fintype Data] [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (T : ScalarData Roots
    (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) Module)
  (hmodules : ∀ e, T.modules e = modules ClockedLocalSystem.terminal
    ClockedLocalSystem.initial ClockedLocalSystem.seed e)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P (codePairs T.codes) T.rootBlock
      (tableRules M input)) H)
  (hcover : DecodedMatchingExtraction.Covered (outer H) (Finset.univ : Finset Data))
  {x : Data → ℝ} {p c b b₀ b₁ : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed
    P (codePairs T.codes) T.rootBlock H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P (codePairs T.codes) T.rootBlock
      (tableRules M input) H hH) Finset.univ hcover x p c b)
  (W : StructuralPhaseCompletion.Witness ClockedLocalSystem.terminal ClockedLocalSystem.initial
    ClockedLocalSystem.seed (codePairs T.codes) T.rootBlock H Finset.univ p c b₀ b₁)

local notation "E" => codePairs T.codes
local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E T.rootBlock (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init mark P E T.rootBlock H hC
local notation "emb" => StructuralCylinderEmbedding.embedding term init mark P E T.rootBlock H hC
  Finset.univ hcover C (p := p) (b₀ := b₀) (b₁ := b₁)
local notation "D" => StructuralPhysicalDefect.moduleDefect term init mark P E T.rootBlock H hL
  Finset.univ hcover

variable [NeZero C.cylinder.width]
  (hunique : (history M input P (codePairs T.codes) T.rootBlock H hH Finset.univ hcover C).UniqueSeed)

noncomputable def labeling : CylinderPhysicalTyping.Labeling term init mark C.cylinder.height C.cylinder.width :=
  StructuralClockedLabeling.labeling M input P E T.rootBlock H hH Finset.univ hcover C
    (history_seed_of_phase M input P E T.rootBlock H hH Finset.univ hcover C W) hunique

noncomputable def presentation (phase : Bool) :
    SaturatedPresentation T (CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width)
      (CylinderPhysicalModel.Event C.cylinder.height C.cylinder.width) :=
  (labeling M input P T H hH hcover C W hunique).presentation T hmodules phase ⟨∅, by simp⟩

variable (kind : Data → Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs T.codes) (outer H) a = {kind a})

include hdecl in
theorem kind_embedding (v : CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width) :
    kind (emb v) = (labeling M input P T H hH hcover C W hunique).kind v := by
  have hk := Finset.singleton_inj.mp ((hdecl (emb v)).symm.trans
    (StructuralCylinderEmbedding.embedding_declared term init mark P E T.rootBlock H hC
      Finset.univ hcover C W v))
  exact hk.trans (StructuralClockedLabeling.physicalKind_eq_labeling M input P E T.rootBlock H hH
    Finset.univ hcover C (history_seed_of_phase M input P E T.rootBlock H hH Finset.univ hcover C W)
    hunique v)

noncomputable def weights (z : Roots → ℝ) (y : Data → ℝ) :
    CompletedProfile.Coord Roots (CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width)
      (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) → ℝ :=
  CoreReservoirComparison.weights kind (labeling M input P T H hH hcover C W hunique).kind emb z y

include hdecl in
theorem weights_probability (z : Roots → ℝ) (y : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z y)) :
    ProbabilityWeights (weights M input P T H hH hcover C W hunique kind z y) :=
  CoreReservoirComparison.weights_probability kind _ emb
    (StructuralCylinderEmbedding.embedding_injective term init mark P E T.rootBlock H hC
      Finset.univ hcover C W)
    (kind_embedding M input P T H hH hcover C W hunique kind hdecl) z y hp

include hmodules in
theorem presentation_defect (phase : Bool) (y : Data → ℝ) (e : Module) :
    ((presentation M input P T hmodules H hH hcover C W hunique phase).relation e).defect (y ∘ emb) =
      CylinderPhysicalModel.moduleDefect phase (y ∘ emb) e :=
  (labeling M input P T H hH hcover C W hunique).presentation_moduleDefect T hmodules phase _ _ e

include W in
theorem exists_phase_defect_bounds : ∃ phase : Bool, ∀ y : Data → ℝ, ∀ e : Module,
    ((presentation M input P T hmodules H hH hcover C W hunique phase).relation e).defect (y ∘ emb) ≤ D y e := by
  obtain ⟨phase, hp⟩ := StructuralCylinderDefect.exists_phase_module_bounds term init mark P E
    T.rootBlock H hC Finset.univ hcover C W
  refine ⟨phase, fun y e => ?_⟩
  rw [presentation_defect]
  exact hp y e

include hdecl in
/-- The actual source score retains its actual root weights, core weights,
payload coefficient, and type totals.  Only nonnegative losses are removed. -/
theorem exists_phase_score_bound (houter : RootShadow.IsOuter H)
    (z : Roots → ℝ) (y : Data → ℝ) (κ : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a) :
    ∃ phase : Bool,
      (∀ e : Module,
        ((presentation M input P T hmodules H hH hcover C W hunique phase).relation e).defect (y ∘ emb) ≤ D y e) ∧
      StructuralDecoratedCylinder.score H z y κ p ≤
        CompletedProfile.score (presentation M input P T hmodules H hH hcover C W hunique phase)
          CylinderPhysicalModel.payload κ (weights M input P T H hH hcover C W hunique kind z y) := by
  obtain ⟨phase, hd⟩ := exists_phase_defect_bounds M input P T hmodules H hH hcover C W hunique
  refine ⟨phase, hd y, ?_⟩
  have hv := StructuralDecoratedCylinder.score_le term init mark P E T.rootBlock H houter hL
    hcover kind hdecl z y κ p hz hy
  rw [macro_eq_phi term init mark T hmodules] at hv
  exact CoreReservoirComparison.score_le_completed
    (presentation M input P T hmodules H hH hcover C W hunique phase)
    CylinderPhysicalModel.payload kind emb z y hz (D y) κ
    (StructuralDecoratedCylinder.score H z y κ p) (hd y) hv

end TuranUniversality.StructuralThree.StructuralClockedCompleted
