module

public import TuranUniversality.StructuralThree.ActualDeclaredNormalization
public import TuranUniversality.StructuralThree.OrdinaryDecoratedSupport
public import TuranUniversality.StructuralThree.StructuralWindowCompiler

@[expose] public section

/-! # Ordinary protected reduction followed by actual ambiguity deletion

The ordinary reduction supplies an actual covered positive carrier and the
inner coefficient. Numerical ambiguity thresholds now give an induced
fully declared carrier with no loss of score. The original active payload
survives, the whole normalized inner decoration is unchanged, and the full
window family remains avoided.
-/

namespace TuranUniversality.StructuralThree.OrdinaryDeclaredReduction

open scoped BigOperators
open Weighted OrdinaryDecoratedReduction OrdinaryDecoratedSupport ProtectedReducedBridge
  RootedGraphSplit ActualCandidatePartition ActualDeclaredNormalization
  StructuralPhysicalTypes DecodedGuardedPatterns DecodedMatchingExtraction

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]
  {n : ℕ} {P : RGraph (Fin n) 3} {E : Kind → Finset (Finset Roots)}
  {payload : Kind} {block : Roots → Block} {L : Finset (Pattern Kind Block)}

/-- A zero-weight active coordinate may be omitted from the coarse support
without changing the actual decorated score. -/
theorem exists_supported_active (R : Result (Data := Data) P E payload block L) :
    ∃ active : Option (OrdinaryDecoratedSupport.Carrier R),
      R.score = coarseScore (OrdinaryDecoratedSupport.graph R) R.coefficient active
        (rootWeight R) (dataWeight R) ∧
      ∀ p, active = some p → R.terminal.active = some p.val := by
  classical
  cases hact : R.terminal.active with
  | none =>
    refine ⟨none, ?_, ?_⟩
    · simp only [coarseScore, add_zero, OrdinaryDecoratedSupport.edgePolynomial,
        OrdinaryDecoratedReduction.Result.score, Terminal.score, hact]
    · intro p hp
      simp at hp
  | some a =>
    by_cases ha : a ∈ dataSupport R.terminal.weights
    · let p : OrdinaryDecoratedSupport.Carrier R := ⟨a,ha⟩
      refine ⟨some p, ?_, ?_⟩
      · exact score_of_active R p hact
      · intro q hq
        have hpq := Option.some.inj hq
        subst q
        rfl
    · have hz := R.terminal.weights_zero_off_support a ha
      refine ⟨none, ?_, ?_⟩
      · simp only [coarseScore, OrdinaryDecoratedSupport.edgePolynomial,
          OrdinaryDecoratedReduction.Result.score, Terminal.score, hact, hz,
          zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
      · intro p hp
        simp at hp

variable {State : Type w} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) Module)
  (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
  (R : Result (Data := Data) P (codePairs S.codes) (StructuralPhysicalTypes.payload terminal)
    S.rootBlock (StructuralWindowCompiler.family terminal initial seed rules))

abbrev DeclaredCarrier :=
  Declared (codePairs S.codes) (OrdinaryDecoratedSupport.graph R)

noncomputable def graph : RGraph (Roots ⊕ DeclaredCarrier terminal initial seed P S rules R) 3 :=
  declaredGraph (codePairs S.codes) (OrdinaryDecoratedSupport.graph R)

noncomputable def declaredKind : DeclaredCarrier terminal initial seed P S rules R →
    StructuralPhysicalTypes.Kind State terminal :=
  kind (codePairs S.codes) (OrdinaryDecoratedSupport.graph R)

theorem graph_isOuter : RootShadow.IsOuter (graph terminal initial seed P S rules R) :=
  declared_isOuter _ _ (OrdinaryDecoratedSupport.isOuter R)

theorem graph_covered : Covered (outer (graph terminal initial seed P S rules R)) Finset.univ :=
  declared_covered _ _ (OrdinaryDecoratedSupport.isOuter R) (OrdinaryDecoratedSupport.covered R)

theorem graph_free : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily terminal initial seed P (codePairs S.codes) S.rootBlock rules)
    (graph terminal initial seed P S rules R) :=
  declared_free _ _ _ (OrdinaryDecoratedSupport.free R
    (StructuralWindowCompiler.positive terminal initial seed rules))

theorem graph_declared (a : DeclaredCarrier terminal initial seed P S rules R) :
    GuardedRootCode.candidates (codePairs S.codes) (outer (graph terminal initial seed P S rules R)) a =
      {declaredKind terminal initial seed P S rules R a} :=
  declared_candidates _ _ a

variable [Nonempty (Roots ⊕ StructuralPhysicalTypes.Kind State terminal)]

/-- Positive gain in an arbitrary ordinary-reduction result produces an
actual fully declared covered model with the same complete inner coefficient.
Declaration, coverage, an active payload, and its score comparison are proved
conclusions. The remaining inputs are explicit numerical thresholds and the
ordinary inner-density gap. -/
theorem exists_fully_declared
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (u : ℝ) (hu : 0 ≤ u) (huε : u ≤ 1/6-ε)
    (hinner : turanDensity P / 6 ≤ u) (hgain : S.macroMaximum < R.score) :
    ∃ (z : Roots → ℝ) (x : DeclaredCarrier terminal initial seed P S rules R → ℝ)
      (p : DeclaredCarrier terminal initial seed P S rules R),
      ProbabilityWeights (Sum.elim z x) ∧ R.terminal.active = some p.val.val ∧ 0 < x p ∧
      GuardedRootCode.candidates (codePairs S.codes)
        (outer (graph terminal initial seed P S rules R)) p = {StructuralPhysicalTypes.payload terminal} ∧
      R.score ≤ (graph terminal initial seed P S rules R).edgePolynomial (Sum.elim z x) +
        R.coefficient * (x p)^3 := by
  let G := OrdinaryDecoratedSupport.graph R
  obtain ⟨active,hscore,hsource⟩ := exists_supported_active R
  change R.score = coarseScore G R.coefficient active (rootWeight R) (dataWeight R) at hscore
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
    hlegal ε L h (rootWeight R) (dataWeight R) R.coefficient u active
    (OrdinaryDecoratedSupport.probability R) hu huε (R.coefficient_le_density.trans hinner)
    (by simpa only [← hscore] using hgain)
  obtain ⟨hw,hprob,p,hactive,hpositive,hbound⟩ := hnorm
  let w := ambiguousMass (codePairs S.codes) G (dataWeight R)
  let z := AmbiguityDeletion.normalize (rootWeight R) w
  let x := AmbiguityDeletion.normalize (fun d : Declared (codePairs S.codes) G =>
    dataWeight R d.val) w
  have horiginal : R.terminal.active = some p.val.val := hsource p.val hactive
  have hsingleton : GuardedRootCode.candidates (codePairs S.codes) R.outerGraph p.val.val =
      {kind (codePairs S.codes) G p} := by
    have hs := candidates_declared (codePairs S.codes) G p
    rw [← RootedDataRestriction.candidates_outer, OrdinaryDecoratedSupport.candidates] at hs
    exact hs
  have hpayload := R.active_declared_payload p.val.val horiginal _ hsingleton
  have hkind := Finset.singleton_inj.mp (hsingleton.symm.trans hpayload)
  refine ⟨z,x,p,hprob,horiginal,hpositive,?_,?_⟩
  · simpa only [graph, hkind] using declared_candidates (codePairs S.codes) G p
  · simpa only [← hscore, graph, z, x, w, G] using hbound

end TuranUniversality.StructuralThree.OrdinaryDeclaredReduction
