module

public import TuranUniversality.StructuralThree.ClockedRawLaw

/-!
# A high original score has positive original inner mass

If the genuine normalized inner coefficient is zero, actual declaration
normalization leaves an outer graph whose score is at most the macro
maximum.  Thus every original score above that maximum has positive inner
mass, and the full coordinate-preserving terminal law is available.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedRawPositiveInner

open TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem coefficient_pos_of_gain
    (R : Result (Data := Data) (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
      (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
      (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
        (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
        (StructuralClockedMachine.rules p.padding β)))
    (hgain : p.scalar.macroMaximum < R.score) : 0 < R.coefficient := by
  obtain ⟨z, x, a, hp, _, _, _, hs⟩ := OrdinaryConcreteDeclaredReduction.exists_fully_declared
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) p.scalar (StructuralClockedMachine.rules p.padding β)
    β R p.modules (2 * p.moduleHalf) p.thresholds.ambiguity hgain
  let G := OrdinaryDeclaredReduction.graph _ _ _ _ _ _ R
  have hW := OrdinaryDeclaredReduction.graph_free (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) p.scalar (StructuralClockedMachine.rules p.padding β) R
  have hcausal := StructuralWindowCompiler.causal_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) G hW
  have hlocal := StructuralCausalRules.local_avoidance (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock G hcausal
  have houter := StructuralDecoratedCylinder.outer_score_le_macro
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock G (OrdinaryDeclaredReduction.graph_isOuter _ _ _ _ _ _ R)
    hlocal (OrdinaryDeclaredReduction.graph_covered _ _ _ _ _ _ R)
    (OrdinaryDeclaredReduction.declaredKind _ _ _ _ _ _ R)
    (OrdinaryDeclaredReduction.graph_declared _ _ _ _ _ _ R) z x
    (fun r => hp.1 (.inl r)) (fun a => hp.1 (.inr a))
  have hmacro := StructuralMacroCap.rawMacro_le_maximum
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) p.scalar p.modules
    (OrdinaryDeclaredReduction.declaredKind _ _ _ _ _ _ R) z x hp
  by_contra hn
  have hz : R.coefficient = 0 := le_antisymm (le_of_not_gt hn) R.coefficient_nonneg
  rw [hz, zero_mul, add_zero] at hs
  exact (not_lt_of_ge (hs.trans (houter.trans hmacro))) hgain

theorem innerMass_pos_of_gain (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hgain : p.scalar.macroMaximum < H.edgePolynomial x) :
    0 < innerMass ((endpointData H).image Sum.inr) x := by
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  obtain ⟨R, _, hi, he, hw, hs⟩ := exists_result_of_model (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β)) (outer H) (inner H) (endpointData H) hm x hx
  rw [union_parts] at hs
  have hc := coefficient_pos_of_gain p β R (hgain.trans_le hs)
  have hnonneg := innerMass_nonneg ((endpointData H).image Sum.inr) x (fun a _ => hx.1 a)
  by_contra hn
  have hz := le_antisymm (le_of_not_gt hn) hnonneg
  have hzcoef := innerCoefficient_eq_zero_of_innerMass_zero (inner H)
    ((endpointData H).image Sum.inr) hm.endpoint.inner_edges x (fun a _ => hx.1 a) (by decide) hz
  unfold Result.coefficient at hc
  rw [hi, he, hw, hzcoef] at hc
  exact lt_irrefl 0 hc

/-- Positive gain in the original host supplies the real terminal law,
without a positive-inner-mass assumption. -/
theorem exists_law_of_gain (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hgain : p.scalar.macroMaximum < H.edgePolynomial x) :
    ∃ C : ClockedRawLaw.Law p H x, H.edgePolynomial x ≤ C.law.expect
      (ProtectedRandomReduction.terminalScore (ClockedRawLaw.outerGraph p H)
        (ClockedRawLaw.actualCoefficient p H x)) :=
  ClockedRawLaw.exists_law p H x β hH hx (innerMass_pos_of_gain p β H hH x hx hgain)

end TuranUniversality.StructuralThree.ClockedRawPositiveInner
