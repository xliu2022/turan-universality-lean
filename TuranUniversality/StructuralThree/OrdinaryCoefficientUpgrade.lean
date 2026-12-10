module

public import TuranUniversality.StructuralThree.OrdinaryDeclaredReduction

@[expose] public section

/-! # Declaration normalization at an arbitrary capped inner coefficient

The finite outer graph, real protected terminal, and active endpoint stay
fixed.  The ambiguity proof is independent of the original inner graph's
coefficient and applies to every numerical coefficient below the proved
cap.  This permits the active-first comparison to use the actual inner
supremum, without pretending that a finite inner graph attains it.
-/

namespace TuranUniversality.StructuralThree.OrdinaryCoefficientUpgrade

open scoped BigOperators
open Weighted OrdinaryDecoratedReduction OrdinaryDecoratedSupport ProtectedReducedBridge
  RootedGraphSplit ActualCandidatePartition ActualDeclaredNormalization
  StructuralPhysicalTypes DecodedGuardedPatterns DecodedMatchingExtraction

set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kinds : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] [DecidableEq Block]
  {n : ℕ} {P : RGraph (Fin n) 3} {E : Kinds → Finset (Finset Roots)}
  {payload : Kinds} {block : Roots → Block} {L : Finset (Pattern Kinds Block)}

theorem exists_supported_active (R : Result (Data := Data) P E payload block L) (κ : ℝ) :
    ∃ active : Option (OrdinaryDecoratedSupport.Carrier R),
      R.terminal.score κ = coarseScore (OrdinaryDecoratedSupport.graph R) κ active
        (rootWeight R) (dataWeight R) ∧
      ∀ p, active = some p → R.terminal.active = some p.val := by
  classical
  cases hact : R.terminal.active with
  | none =>
    refine ⟨none, ?_, ?_⟩
    · simp only [coarseScore, add_zero, OrdinaryDecoratedSupport.edgePolynomial,
        Terminal.score, hact]
    · intro p hp
      simp at hp
  | some a =>
    by_cases ha : a ∈ dataSupport R.terminal.weights
    · let p : OrdinaryDecoratedSupport.Carrier R := ⟨a, ha⟩
      refine ⟨some p, ?_, ?_⟩
      · simp only [coarseScore, OrdinaryDecoratedSupport.edgePolynomial,
          Terminal.score, hact, dataWeight, p]
      · intro q hq
        have hpq := Option.some.inj hq
        subst q
        rfl
    · have hz := R.terminal.weights_zero_off_support a ha
      refine ⟨none, ?_, ?_⟩
      · simp only [coarseScore, OrdinaryDecoratedSupport.edgePolynomial,
          Terminal.score, hact, hz, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
      · intro p hp
        simp at hp

variable {State : Type w} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) Module)
  (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
  (R : Result (Data := Data) P (codePairs S.codes) (StructuralPhysicalTypes.payload terminal)
    S.rootBlock (StructuralWindowCompiler.family terminal initial seed rules))
  [Nonempty (Roots ⊕ StructuralPhysicalTypes.Kind State terminal)]

theorem exists_fully_declared
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (κ u : ℝ) (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hgain : S.macroMaximum < R.terminal.score κ) :
    ∃ (z : Roots → ℝ)
      (x : OrdinaryDeclaredReduction.DeclaredCarrier terminal initial seed P S rules R → ℝ)
      (p : OrdinaryDeclaredReduction.DeclaredCarrier terminal initial seed P S rules R),
      ProbabilityWeights (Sum.elim z x) ∧ R.terminal.active = some p.val.val ∧ 0 < x p ∧
      GuardedRootCode.candidates (codePairs S.codes)
        (outer (OrdinaryDeclaredReduction.graph terminal initial seed P S rules R)) p =
          {StructuralPhysicalTypes.payload terminal} ∧
      R.terminal.score κ ≤ (OrdinaryDeclaredReduction.graph terminal initial seed P S rules R).edgePolynomial
        (Sum.elim z x) + κ * (x p)^3 := by
  let G := OrdinaryDecoratedSupport.graph R
  obtain ⟨active, hscore, hsource⟩ := exists_supported_active R κ
  change R.terminal.score κ = coarseScore G κ active (rootWeight R) (dataWeight R) at hscore
  have hW := OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive terminal initial seed rules)
  have hC := StructuralWindowCompiler.causal_avoidance terminal initial seed P
    (codePairs S.codes) S.rootBlock rules G hW
  have hLocal := StructuralCausalRules.local_avoidance terminal initial seed P
    (codePairs S.codes) S.rootBlock G hC
  have hlegal : ∀ a, (GuardedRootCode.candidates (codePairs S.codes) G a).Nonempty := by
    intro a
    have heq : GuardedRootCode.candidates (codePairs S.codes) G a =
        GuardedRootCode.candidates (codePairs S.codes) R.outerGraph a.val := by
      rw [← RootedDataRestriction.candidates_outer]
      exact OrdinaryDecoratedSupport.candidates R a
    rw [heq]
    exact R.model.code_legal a.val
  have hnorm := ActualDeclaredNormalization.normalize_of_positive_gain terminal initial seed P S
    hmodules G (OrdinaryDecoratedSupport.isOuter R) hLocal (OrdinaryDecoratedSupport.covered R)
    hlegal ε L h (rootWeight R) (dataWeight R) κ u active
    (OrdinaryDecoratedSupport.probability R) hu huε hκ (by simpa only [← hscore] using hgain)
  obtain ⟨hw, hprob, p, hactive, hpositive, hbound⟩ := hnorm
  let w := ambiguousMass (codePairs S.codes) G (dataWeight R)
  let z := AmbiguityDeletion.normalize (rootWeight R) w
  let x := AmbiguityDeletion.normalize (fun d : Declared (codePairs S.codes) G => dataWeight R d.val) w
  have horiginal : R.terminal.active = some p.val.val := hsource p.val hactive
  have hsingleton : GuardedRootCode.candidates (codePairs S.codes) R.outerGraph p.val.val =
      {kind (codePairs S.codes) G p} := by
    have hs := candidates_declared (codePairs S.codes) G p
    rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates] at hs
    exact hs
  have hpayload := R.active_declared_payload p.val.val horiginal _ hsingleton
  have hkind := Finset.singleton_inj.mp (hsingleton.symm.trans hpayload)
  refine ⟨z, x, p, hprob, horiginal, hpositive, ?_, ?_⟩
  · simpa only [OrdinaryDeclaredReduction.graph, hkind] using declared_candidates (codePairs S.codes) G p
  · simpa only [← hscore, OrdinaryDeclaredReduction.graph, z, x, w, G] using hbound

end TuranUniversality.StructuralThree.OrdinaryCoefficientUpgrade
