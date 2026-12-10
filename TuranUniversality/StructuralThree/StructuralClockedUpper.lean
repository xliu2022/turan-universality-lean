module

public import TuranUniversality.StructuralThree.StructuralClockedCanonicalScore
public import TuranUniversality.StructuralThree.StructuralClockedGain

/-!
# Actual decorated scores are bounded by the fixed completed optimization

Positive gain supplies the physical budget, phase, and full primitive
cylinder.  Exact machine-history uniqueness then places its comparison
vector on the same fixed completed core.  The numerical catalogue
thresholds discharge the root-block and mass bounds automatically.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedUpper

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralClockedMachineSemantics StructuralActualScore StructuralDecoratedCylinder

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
  {n : ℕ} (P : RGraph (Fin n) 3)
  (T : ScalarData Roots
    (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) Module)
  (hmodules : ∀ e, T.modules e = modules ClockedLocalSystem.terminal
    ClockedLocalSystem.initial ClockedLocalSystem.seed e)
  (H : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter H)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P (codePairs T.codes) T.rootBlock
      (tableRules M input)) H)
  (hcover : DecodedMatchingExtraction.Covered (outer H) (Finset.univ : Finset Data))
  (kind : Data → Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs T.codes) (outer H) a = {kind a})
  [Nonempty (Roots ⊕ Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)]

local notation "E" => codePairs T.codes
local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E T.rootBlock (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init mark P E T.rootBlock H hC

include houter hH hcover hdecl in
theorem comparison_of_gain (A : ClockedLocalSystem.AcceptingHistory M input)
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates E (outer H) p = {payload term})
    (κ u v γ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u)
    (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hZ : ∀ e, 2 * γ ≤ blockMass T.rootBlock z e)
    (hgain : T.macroMaximum < score H z x κ p) :
    ∃ phase : Bool,
      ∃ q : CompletedProfile.Coord Roots
        (CylinderPhysicalModel.Vertex A.height (A.interior + 2))
        (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) → ℝ,
        ProbabilityWeights q ∧ score H z x κ p ≤
          CompletedProfile.score
            (ClockedPhysicalCore.presentation M A.rows A.initial A.terminal A.steps T hmodules phase)
            CylinderPhysicalModel.payload κ q := by
  have hz := fun r => hp.1 (Sum.inl r)
  have hx := fun a => hp.1 (Sum.inr a)
  have hmacro := StructuralMacroCap.rawMacro_le_maximum term init mark T hmodules kind z x hp
  have hv : 0 ≤ v := (Finset.sum_nonneg fun a _ => hx a).trans hmass
  have hγpos : 0 < γ := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hu) hv) hγ
  have hd := budget_of_positive_score term init mark P E T.rootBlock H houter hL hcover kind hdecl
    z x p hz hx T.macroMaximum κ u γ hγpos hZ hmacro hκ hgain
  obtain ⟨c, b₀, b₁, W, b, t, _, _, C, _⟩ :=
    phase_and_legal_cylinder_of_positive_score term init mark P E T.rootBlock H houter hcover
      kind hdecl (tableRules M input) hH z x p hz hx hpayload
      T.macroMaximum κ u v γ hu hmass hγ hZ hmacro hκ hgain
  exact StructuralClockedCanonicalScore.exists_comparison_of_budget M input P T hmodules H hH
    hcover C W kind hdecl A houter hx u v γ hu hmass hγ hd z x κ hp

include houter hH hcover hdecl in
theorem comparison_of_gain_at_thresholds (A : ClockedLocalSystem.AcceptingHistory M input)
    (ε u : ℝ) (L ℓ : ℕ)
    (h : StructuralScoreLocalization.Thresholds term T ε u L ℓ)
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates E (outer H) p = {payload term})
    (κ : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ u) (huε : u ≤ 1 / 6 - ε)
    (hgain : T.macroMaximum < score H z x κ p) :
    ∃ phase : Bool,
      ∃ q : CompletedProfile.Coord Roots
        (CylinderPhysicalModel.Vertex A.height (A.interior + 2))
        (Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) → ℝ,
        ProbabilityWeights q ∧ score H z x κ p ≤
          CompletedProfile.score
            (ClockedPhysicalCore.presentation M A.rows A.initial A.terminal A.steps T hmodules phase)
            CylinderPhysicalModel.payload κ q := by
  obtain ⟨hmass, hZ, hγ⟩ := StructuralScoreLocalization.localized_of_positive_score
    term init mark T P hmodules H houter hL hcover kind hdecl ε u L ℓ h z x κ p hp hu hκ huε hgain
  exact comparison_of_gain M input P T hmodules H houter hH hcover kind hdecl A
    z x p hp hpayload κ u _ _ hu hκ hmass hγ hZ hgain

include houter hH hcover hdecl in
/-- A bound for the two genuine finite completed optimizations is an
upper bound for every actual decorated graph.  The graph itself supplies
the comparison vector whenever its score exceeds the macro maximum. -/
theorem score_le_completed_bound_at_thresholds (A : ClockedLocalSystem.AcceptingHistory M input)
    (ε u : ℝ) (L length : ℕ)
    (h : StructuralScoreLocalization.Thresholds term T ε u L length)
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hp : ProbabilityWeights (Sum.elim z x))
    (hpayload : GuardedRootCode.candidates E (outer H) p = {payload term})
    (κ ℓ F : ℝ) (hu : 0 ≤ u) (hκ : κ ≤ ℓ) (hℓ : ℓ ≤ u) (huε : u ≤ 1 / 6 - ε)
    (hmacro : T.macroMaximum ≤ F)
    (hF : ∀ phase q, ProbabilityWeights q →
      CompletedProfile.score
        (ClockedPhysicalCore.presentation M A.rows A.initial A.terminal A.steps T hmodules phase)
        CylinderPhysicalModel.payload ℓ q ≤ F) :
    score H z x κ p ≤ F := by
  by_cases hgain : T.macroMaximum < score H z x κ p
  · obtain ⟨phase, q, hq, hs⟩ := comparison_of_gain_at_thresholds M input P T hmodules H houter
      hH hcover kind hdecl A ε u L length h z x p hp hpayload κ hu (hκ.trans hℓ) huε hgain
    exact hs.trans ((CompletedProfile.score_mono_coefficient _ _ κ ℓ hκ q hq).trans (hF phase q hq))
  · exact (le_of_not_gt hgain).trans hmacro

end TuranUniversality.StructuralThree.StructuralClockedUpper
