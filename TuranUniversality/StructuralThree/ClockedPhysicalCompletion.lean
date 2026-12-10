module

public import TuranUniversality.StructuralThree.ActualPhysicalCompletion
public import TuranUniversality.StructuralThree.ClockedClosedCore

/-! # Every missing physical-link edge is paid for by the actual deficit -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedPhysicalCompletion

open scoped BigOperators
open TuranUniversality.Computation Effective Weighted ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC

noncomputable def graph : RGraph (p.Roots ⊕ Data) 3 :=
  ActualPhysicalCompletion.graph term init seed P p.scalar G hL hcover kind hdecl

theorem edges_subset : G.edges ⊆ (graph p β G hG hcover kind hdecl).edges :=
  ActualPhysicalCompletion.edges_subset term init seed P p.scalar G hL hcover kind hdecl

noncomputable def loss (z : p.Roots → ℝ) (x : Data → ℝ) : ℝ :=
  (graph p β G hG hcover kind hdecl).missingEdgeWeight G (Sum.elim z x)

theorem loss_nonneg (z : p.Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    0 ≤ loss p β G hG hcover kind hdecl z x :=
  ActualPhysicalCompletion.loss_nonneg term init seed P p.scalar G hL hcover kind hdecl z x hz hx

theorem loss_eq_sub (z : p.Roots → ℝ) (x : Data → ℝ) :
    loss p β G hG hcover kind hdecl z x =
      (graph p β G hG hcover kind hdecl).edgePolynomial (Sum.elim z x) -
        G.edgePolynomial (Sum.elim z x) :=
  RGraph.missingEdgeWeight_eq_sub _ _ (edges_subset p β G hG hcover kind hdecl) _

variable (houter : RootShadow.IsOuter G) (A : History p β) (phase : Bool)
  (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (Q : Comparison p β G hG hcover A phase kind z x a κ)

include houter in
theorem completed_score_le (hz : ∀ r, 0 ≤ z r) :
    StructuralDecoratedCylinder.score (graph p β G hG hcover kind hdecl) z x κ a ≤
      score (presentation p A phase) CylinderPhysicalModel.payload κ Q.weights := by
  apply CoreReservoirComparison.score_le_completed
    (presentation p A phase) CylinderPhysicalModel.payload kind Q.embedding z x hz
    (ClockedClosedCore.moduleDefect p β G hG hcover x) κ _ Q.defect_le
  rw [Q.payload_eq]
  unfold StructuralDecoratedCylinder.score
  rw [graph, ActualPhysicalCompletion.outer_edgePolynomial term init seed P p.scalar
    G hL hcover kind hdecl p.modules houter]
  exact le_rfl

include houter Q in
/-- This is the literal weight of all missing root triples, code edges,
and seven module links on the original declared carrier. -/
theorem loss_le_deficit (hp : ProbabilityWeights (Sum.elim z x))
    (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β) :
    loss p β G hG hcover kind hdecl z x ≤
      densityScore p β - StructuralDecoratedCylinder.score G z x κ a := by
  have hb := completed_score_le p β G hG hcover kind hdecl houter A phase z x a κ Q
    (fun r => hp.1 (.inl r))
  have hw := Q.probability hp
  have hm := score_mono_coefficient (presentation p A phase) CylinderPhysicalModel.payload
    κ (ClockedCompletedUpper.innerCoefficient β) hκ Q.weights hw
  have hu := completed_le_densityScore p β A phase Q.weights hw
  have hh := hb.trans (hm.trans hu)
  rw [loss_eq_sub p β G hG hcover kind hdecl z x]
  unfold StructuralDecoratedCylinder.score at hh ⊢
  linarith

end TuranUniversality.StructuralThree.ClockedPhysicalCompletion
