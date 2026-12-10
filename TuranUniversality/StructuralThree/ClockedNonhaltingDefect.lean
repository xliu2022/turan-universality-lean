module

public import TuranUniversality.StructuralThree.ClockedDeclaredMargins
public import TuranUniversality.StructuralThree.ClockedNonhaltingBounds

/-!
# Nonhalting forces an actual quantitative physical-defect loss

The literal budget would otherwise produce an actual phase, legal cylinder,
and halting machine history.  Strong root margins leave a fixed part of the
physical penalty after paying for the entire inner reward.  Thus both
physical defect and payload mass cubed are controlled by the original
declared-host score deficit.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedNonhaltingDefect

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit StructuralActualScore ClockedDeclaredMargins

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord) (hβ : ¬ WordHalts β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)

local notation "term" => StructuralClockedMachine.terminal p.padding
local notation "init" => StructuralClockedMachine.initial p.padding
local notation "seed" => StructuralClockedMachine.seed p.padding
local notation "P" => decodeGraph (forbiddenCompiler β)
local notation "E" => codePairs p.scalar.codes
local notation "rules" => StructuralClockedMachine.rules p.padding β
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E p.scalar.rootBlock rules G hG
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E p.scalar.rootBlock G hC

noncomputable def defect (x : Data → ℝ) : ℝ :=
  StructuralPhysicalDefect.totalDefect term init seed P E p.scalar.rootBlock G hL Finset.univ hcover x

include hβ in
theorem payload_budget_obstruction (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (a : Data) (hpay : GuardedRootCode.candidates E (outer G) a = {payload term})
    (hmass : ∑ a, x a ≤ (Fintype.card p.PhysicalKinds : ℝ) / (Fintype.card p.Roots : ℝ)) :
    ConcreteInnerGap.uniformUpper * (x a)^3 ≤ gamma p * defect p β G hG hcover x := by
  by_contra hn
  have hd : defect p β G hG hcover x < ConcreteInnerGap.uniformUpper * (x a)^3 / gamma p := by
    apply (lt_div_iff₀ (gamma_pos p)).mpr
    nlinarith [lt_of_not_ge hn]
  obtain ⟨c, b₀, b₁, W, b, t, _, _, C, _⟩ :=
    StructuralLegalCylinder.phase_and_legal_cylinder_of_budget term init seed P E p.scalar.rootBlock
      G Finset.univ hcover rules hG x hx (by simp) a (Finset.mem_univ a) hpay
      ConcreteInnerGap.uniformUpper
      ((Fintype.card p.PhysicalKinds : ℝ) / (Fintype.card p.Roots : ℝ)) (gamma p)
      ConcreteInnerGap.uniformUpper_bounds.1.le hmass (gate p) hd
  exact hβ ((p.machine_correct β).mp
    (StructuralClockedMachineSemantics.phase_cylinder_halts
      (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
      P E p.scalar.rootBlock G hG Finset.univ hcover C W))

variable (houter : RootShadow.IsOuter G) (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})
  (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (hp : ProbabilityWeights (Sum.elim z x))
  (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)
  (hpay : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a =
    {payload (StructuralClockedMachine.terminal p.padding)})

include hβ houter hdecl hp hκ hpay in
theorem score_add_defect_le_macro
    (hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ a) :
    StructuralDecoratedCylinder.score G z x κ a +
        (gamma p / 2) * defect p β G hG hcover x ≤
      p.scalar.phi z ((typePartition kind).mass x) := by
  obtain ⟨hmass, hZ⟩ := mass_and_block_bounds p β G houter hG hcover kind hdecl z x a κ hp hκ hnear
  have hz := fun r => hp.1 (.inl r)
  have hx := fun d => hp.1 (.inr d)
  have hb := payload_budget_obstruction p β hβ G hG hcover x hx a hpay hmass
  have hpen := StructuralPhysicalDefect.weightedPenalty_ge term init seed P E p.scalar.rootBlock
    G hL Finset.univ hcover (blockMass p.scalar.rootBlock z) x (3 * gamma p / 2)
    (fun e => by nlinarith [hZ e])
  have hv := StructuralDecoratedCylinder.score_le term init seed P E p.scalar.rootBlock
    G houter hL hcover kind hdecl z x κ a hz hx
  rw [macro_eq_phi term init seed p.scalar p.modules] at hv
  have hk := mul_le_mul_of_nonneg_right
    (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) (pow_nonneg (hx a) 3)
  change κ * (x a)^3 ≤ ConcreteInnerGap.uniformUpper * (x a)^3 at hk
  change (3 * gamma p / 2) * defect p β G hG hcover x ≤ _ at hpen
  nlinarith only [hb, hpen, hv, hk]

include hβ houter hdecl hp hκ hpay in
theorem losses_le_deficit
    (hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ a) :
    (gamma p / 2) * defect p β G hG hcover x ≤
        p.scalar.macroMaximum - StructuralDecoratedCylinder.score G z x κ a ∧
      (ConcreteInnerGap.uniformUpper / 2) * (x a)^3 ≤
        p.scalar.macroMaximum - StructuralDecoratedCylinder.score G z x κ a := by
  have hs := score_add_defect_le_macro p β hβ G hG hcover houter kind hdecl z x a κ hp hκ hpay hnear
  have hm := p.scalar.jointPhi_le_macroMaximum _ (StructuralMacroCap.probability kind z x hp)
  change p.scalar.phi z ((typePartition kind).mass x) ≤ p.scalar.macroMaximum at hm
  have hmass := (mass_and_block_bounds p β G houter hG hcover kind hdecl z x a κ hp hκ hnear).1
  have hb := payload_budget_obstruction p β hβ G hG hcover x (fun d => hp.1 (.inr d)) a hpay hmass
  constructor <;> nlinarith only [hs, hm, hb]

end TuranUniversality.StructuralThree.ClockedNonhaltingDefect
