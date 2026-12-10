module

public import TuranUniversality.StructuralThree.StructuralClockedCanonicalScore
public import TuranUniversality.StructuralThree.CylinderPhysicalTransportDetails
public import TuranUniversality.StructuralThree.ActualCoreComparison

/-!
# The canonical completed comparison retains actual original vertices

Machine-history uniqueness transports the whole injected physical core to
the fixed accepting history.  The output includes the original injection,
its payload and all types, and each actual module defect comparison.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedComparison

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralClockedMachineSemantics StructuralClockedHistory
  StructuralActualScore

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
local notation "D" => StructuralPhysicalDefect.moduleDefect term init mark P E T.rootBlock H hL
  Finset.univ hcover
local notation "DT" => StructuralPhysicalDefect.totalDefect term init mark P E T.rootBlock H hL
  Finset.univ hcover

include C W hdecl in
theorem witness_of_budget (A : ClockedLocalSystem.AcceptingHistory M input)
    (houter : RootShadow.IsOuter H) (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : DT x < u * (x p)^3 / γ)
    (z : Roots → ℝ) (y : Data → ℝ) (κ : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hy : ∀ a, 0 ≤ y a) :
    ∃ phase : Bool, Nonempty (ActualCoreComparison.Witness
      (ClockedPhysicalCore.presentation M A.rows A.initial A.terminal A.steps T hmodules phase)
      CylinderPhysicalModel.payload kind p z y κ
      (StructuralDecoratedCylinder.score H z y κ p) (D y)) := by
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
  let ε := CylinderPhysicalTransport.vertexEquiv hh.symm hw.symm
  let f₀ := StructuralCylinderEmbedding.embedding term init mark P E T.rootBlock H hC
    Finset.univ hcover C (p := p) (b₀ := b₀) (b₁ := b₁)
  let f : CylinderPhysicalModel.Vertex A.height (A.interior + 2) ↪ Data :=
    ⟨f₀ ∘ ε.symm,
      (StructuralCylinderEmbedding.embedding_injective term init mark P E T.rootBlock H hC
        Finset.univ hcover C W).comp ε.symm.injective⟩
  have hstate : ∀ c, L.state c = L'.state (CylinderPhysicalTransport.cellEquiv hh.symm hw.symm c) := by
    intro c
    rw [CylinderPhysicalTransport.cellEquiv_apply]
    exact (hstates c.1 c.2).symm
  obtain ⟨phase, hphase⟩ := StructuralClockedCompleted.exists_phase_defect_bounds M input P T
    hmodules H hH hcover C W hunique
  refine ⟨phase, ⟨{
    embedding := f
    kind_eq := ?_
    payload_eq := ?_
    defect_le := ?_
    raw_bound := ?_
  }⟩⟩
  · intro i
    change kind (f₀ (ε.symm i)) = L'.kind i
    calc
      _ = L.kind (ε.symm i) :=
        StructuralClockedCompleted.kind_embedding M input P T H hH hcover C W hunique kind hdecl _
      _ = L'.kind (ε (ε.symm i)) :=
        CylinderPhysicalTransport.kind_eq hh.symm hw.symm L L' hstate _
      _ = _ := congrArg L'.kind (ε.apply_symm_apply i)
  · change f₀ (ε.symm CylinderPhysicalModel.payload) = p
    rw [CylinderPhysicalTransport.vertexEquiv_symm_payload]
    rfl
  · intro e
    have hcomp : (y ∘ f) ∘ ε = y ∘ f₀ := by
      funext i
      exact congrArg (y ∘ f₀) (ε.symm_apply_apply i)
    have heq := CylinderPhysicalTransport.relation_defect_eq T hmodules hh.symm hw.symm
      L L' hstate phase (y ∘ f) e
    change ((StructuralClockedCompleted.presentation M input P T hmodules H hH hcover C W hunique phase).relation e).defect
      ((y ∘ f) ∘ ε) = _ at heq
    rw [hcomp] at heq
    exact heq.symm.trans_le (hphase y e)
  · have h := StructuralDecoratedCylinder.score_le term init mark P E T.rootBlock H houter hL
      hcover kind hdecl z y κ p hz hy
    rwa [macro_eq_phi term init mark T hmodules] at h

end TuranUniversality.StructuralThree.StructuralClockedComparison
