module

public import TuranUniversality.StructuralThree.StructuralClockedCompleted
public import TuranUniversality.StructuralThree.StructuralClockedCanonical
public import TuranUniversality.StructuralThree.CylinderPhysicalTransport
public import TuranUniversality.StructuralThree.ClockedPhysicalCore

/-!
# Every actual positive-budget graph is bounded by the same canonical core

The physical budget determines a primitive actual history.  Genuine
machine determinism and synchronization identify that whole history with
any fixed accepting history of the same input.  Transporting all core
coordinates gives a probability vector on the fixed completed core whose
score bounds the original decorated score.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedCanonicalScore

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralClockedMachineSemantics StructuralClockedHistory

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
  (kind : Data → Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs T.codes) (outer H) a = {kind a})

local notation "E" => codePairs T.codes
local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E T.rootBlock (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init mark P E T.rootBlock H hC
local notation "D" => StructuralPhysicalDefect.totalDefect term init mark P E T.rootBlock H hL
  Finset.univ hcover

include C W hdecl in
/-- There is no assumed simulation, frame, canonical-width, closure, or
score-correctness property.  The core is read from actual incidences and
then identified using the proved unique accepting history. -/
theorem exists_comparison_of_budget (A : ClockedLocalSystem.AcceptingHistory M input)
    (houter : RootShadow.IsOuter H) (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ)
    (z : Roots → ℝ) (y : Data → ℝ) (κ : ℝ)
    (hp : ProbabilityWeights (Sum.elim z y)) :
    ∃ phase : Bool,
      ∃ q : CompletedProfile.Coord Roots
        (CylinderPhysicalModel.Vertex A.height (A.interior + 2))
        (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) → ℝ,
        ProbabilityWeights q ∧ StructuralDecoratedCylinder.score H z y κ p ≤
          CompletedProfile.score
            (ClockedPhysicalCore.presentation M A.rows A.initial A.terminal A.steps T hmodules phase)
            CylinderPhysicalModel.payload κ q := by
  let : NeZero C.cylinder.width := ⟨Nat.ne_of_gt C.cylinder.width_pos⟩
  have hunique := StructuralClockedPrimitive.unique_seed_of_budget M input P E T.rootBlock H hH
    Finset.univ hcover C hx u v γ hu hmass hγ hD
  obtain ⟨B, hB⟩ := StructuralClockedCanonical.matches_of_budget M input P E T.rootBlock H hH
    Finset.univ hcover C W hx u v γ hu hmass hγ hD
  have hAB := ClockedLocalSystem.AcceptingHistory.unique B A
  subst B
  obtain ⟨hw, hh, hstates⟩ := hB
  let L := StructuralClockedCompleted.labeling M input P T H hH hcover C W hunique
  let L' := ClockedPhysicalCore.labeling M A.rows A.initial A.terminal A.steps
  let ε := CylinderPhysicalTransport.coordEquiv Roots (Kind (ClockedLocalSystem.State Γ Λ) term)
    hh.symm hw.symm
  let q₀ := StructuralClockedCompleted.weights M input P T H hH hcover C W hunique kind z y
  let q₁ := q₀ ∘ ε.symm
  have heq : q₁ ∘ ε = q₀ := by
    funext a
    exact congrArg q₀ (ε.symm_apply_apply a)
  have hprob : ProbabilityWeights q₀ :=
    StructuralClockedCompleted.weights_probability M input P T H hH hcover C W hunique kind hdecl z y hp
  have hprob' : ProbabilityWeights q₁ := by
    apply (CylinderPhysicalTransport.probability_iff hh.symm hw.symm q₁).mp
    simpa only [← heq] using hprob
  obtain ⟨phase, _, hscore⟩ := StructuralClockedCompleted.exists_phase_score_bound M input P T
    hmodules H hH hcover C W hunique kind hdecl houter z y κ
    (fun r => hp.1 (.inl r)) (fun a => hp.1 (.inr a))
  have hstate : ∀ c, L.state c = L'.state (CylinderPhysicalTransport.cellEquiv hh.symm hw.symm c) := by
    intro c
    rw [CylinderPhysicalTransport.cellEquiv_apply]
    exact (hstates c.1 c.2).symm
  have hs := CylinderPhysicalTransport.score_eq T hmodules hh.symm hw.symm L L' hstate phase κ q₁
  change CompletedProfile.score
    (StructuralClockedCompleted.presentation M input P T hmodules H hH hcover C W hunique phase)
    CylinderPhysicalModel.payload κ (q₁ ∘ ε) = _ at hs
  rw [heq] at hs
  exact ⟨phase, q₁, hprob', hscore.trans_eq hs⟩

end TuranUniversality.StructuralThree.StructuralClockedCanonicalScore
