module

public import TuranUniversality.StructuralThree.ClockedCompletedUpper

/-! # Strict scalar margins for actual declared scores in the macro strip -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedDeclaredMargins

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  Weighted StructuralPhysicalTypes RootedGraphSplit StructuralActualScore

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def gamma (p : Parameters) : ℝ :=
  (2 * p.moduleHalf : ℕ) / (4 * (Fintype.card p.Roots : ℝ))

theorem gate (p : Parameters) :
    128 * ConcreteInnerGap.uniformUpper *
        ((Fintype.card p.PhysicalKinds : ℝ) / (Fintype.card p.Roots : ℝ)) < gamma p := by
  simpa only [gamma, Nat.cast_mul, Nat.cast_ofNat] using
    StructuralPositiveGain.paper_gate_coefficient ConcreteInnerGap.uniformUpper
    (Fintype.card p.PhysicalKinds) (Fintype.card p.Roots) (2 * p.moduleHalf)
    ((Fintype.card p.PhysicalKinds : ℝ) / (Fintype.card p.Roots : ℝ))
    ConcreteInnerGap.uniformUpper_bounds.1.le
    (by exact_mod_cast p.thresholds.ambiguity.roots_pos) le_rfl
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using p.thresholds.core_reserve)

theorem gamma_pos (p : Parameters) : 0 < gamma p := by
  have h := gate p
  have hu := ConcreteInnerGap.uniformUpper_bounds.1.le
  have hm : (0 : ℝ) ≤ Fintype.card p.PhysicalKinds := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ Fintype.card p.Roots := Nat.cast_nonneg _
  exact lt_of_le_of_lt (by positivity) h

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})
  (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (hp : ProbabilityWeights (Sum.elim z x))
  (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)

include houter hG hcover hdecl hp hκ in
theorem margins_of_near
    (hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ a) :
    (∀ r, 15 / (16 * (Fintype.card p.Roots : ℝ)) < z r ∧
      z r < 17 / (16 * (Fintype.card p.Roots : ℝ))) ∧
    (∀ A, 7 / (16 * (Fintype.card p.Roots : ℝ)) < (typePartition kind).mass x A ∧
      (typePartition kind).mass x A < 9 / (16 * (Fintype.card p.Roots : ℝ))) := by
  have hcausal := StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G hG
  have hlocal := StructuralCausalRules.local_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock G hcausal
  have hz := fun r => hp.1 (.inl r)
  have hx := fun d => hp.1 (.inr d)
  have hm : rootMass z + (typeMass ((typePartition kind).mass x) + 0) = 1 := by
    rw [typeMass_mass, add_zero]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, rootMass] using hp.2
  have hcap := StructuralScoreLocalization.score_le_cappedScore
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) p.scalar (decodeGraph (forbiddenCompiler β)) p.modules
    G houter hlocal hcover kind hdecl z x κ ConcreteInnerGap.uniformUpper
    OrdinaryConcreteDeclaredReduction.epsilon a hz hx ConcreteInnerGap.uniformUpper_bounds.1.le
    (hκ.trans (ClockedCompletedUpper.innerCoefficient_le β)) OrdinaryConcreteDeclaredReduction.uniformUpper_le
  exact p.scalar.pointwise_strict_margins_near_maximum z ((typePartition kind).mass x) 0 0
    OrdinaryConcreteDeclaredReduction.epsilon (StructuralDecoratedCylinder.score G z x κ a)
    (2 * p.moduleHalf) p.thresholds.ambiguity.kinds_pos hz (StructuralThree.mass_nonneg kind x hx)
    (by norm_num) (by norm_num) hm p.thresholds.ambiguity.epsilon_pos
    p.thresholds.ambiguity.epsilon_mass p.thresholds.ambiguity.module_bound
    p.thresholds.ambiguity.reference_size p.thresholds.ambiguity.localization_size
    p.thresholds.ambiguity.quartic_size hcap hnear p.thresholds.root_size p.thresholds.type_size

include houter hG hcover hdecl hp hκ in
theorem mass_and_block_bounds
    (hnear : p.scalar.macroMaximum - 1 / (Fintype.card p.Roots : ℝ)^3 ≤
      StructuralDecoratedCylinder.score G z x κ a) :
    (∑ d, x d) ≤ (Fintype.card p.PhysicalKinds : ℝ) / (Fintype.card p.Roots : ℝ) ∧
      ∀ e, 3 * gamma p ≤ blockMass p.scalar.rootBlock z e := by
  have hm := margins_of_near p β G houter hG hcover kind hdecl z x a κ hp hκ hnear
  have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have ht (A : p.PhysicalKinds) : (typePartition kind).mass x A ≤ 1 / (Fintype.card p.Roots : ℝ) := by
    apply (hm.2 A).2.le.trans
    apply (div_le_div_iff₀ (by positivity) hq).mpr
    nlinarith
  have hr (r : p.Roots) : 3 / (4 * (Fintype.card p.Roots : ℝ)) ≤ z r := by
    apply le_trans _ (hm.1 r).1.le
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  constructor
  · calc
      (∑ d, x d) = typeMass ((typePartition kind).mass x) := (typeMass_mass kind x).symm
      _ ≤ ∑ _ : p.PhysicalKinds, 1 / (Fintype.card p.Roots : ℝ) :=
        Finset.sum_le_sum fun A _ => ht A
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  · intro e
    have hcard : ((2 * p.moduleHalf : ℕ) : ℝ) ≤ (p.scalar.moduleRoots e).card := by
      exact_mod_cast p.thresholds.block_lower e
    have hs := Finset.sum_le_sum (s := p.scalar.moduleRoots e) (fun r _ => hr r)
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    have hmul := mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ 3 / (4 * (Fintype.card p.Roots : ℝ)) by positivity)
    calc
      3 * gamma p = ((2 * p.moduleHalf : ℕ) : ℝ) *
          (3 / (4 * (Fintype.card p.Roots : ℝ))) := by unfold gamma; ring
      _ ≤ ((p.scalar.moduleRoots e).card : ℝ) * (3 / (4 * (Fintype.card p.Roots : ℝ))) := hmul
      _ ≤ _ := hs

end TuranUniversality.StructuralThree.ClockedDeclaredMargins
