module

public import TuranUniversality.StructuralThree.OrdinaryDecoratedReduction
public import TuranUniversality.StructuralThree.RootedDataRestriction

@[expose] public section

/-! # The actual positive carrier of a reduced decorated model

Restriction deletes zero-weight data only. It preserves the outer polynomial
and the complete candidate sets, and retains all roots and every compiled
positive rule. Its entire data carrier is covered as a proved consequence of
the finite reduction. The inner graph stays in the original decoration.
-/

namespace TuranUniversality.StructuralThree.OrdinaryDecoratedSupport

open scoped BigOperators
open OrdinaryDecoratedReduction ProtectedReducedBridge RootedGraphSplit
  DecodedGuardedPatterns DecodedMatchingExtraction

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]
  {n : ℕ} {P : RGraph (Fin n) 3}
  {E : Kind → Finset (Finset Roots)} {payload : Kind} {block : Roots → Block}
  {L : Finset (Pattern Kind Block)}

abbrev Carrier (R : Result (Data := Data) P E payload block L) :=
  ↥(dataSupport R.terminal.weights)

noncomputable def graph (R : Result (Data := Data) P E payload block L) :
    RGraph (Roots ⊕ Carrier R) 3 :=
  RootedDataRestriction.graph R.outerGraph (dataSupport R.terminal.weights)

noncomputable def rootWeight (R : Result (Data := Data) P E payload block L) (i : Roots) : ℝ :=
  R.terminal.weights (Sum.inl i)

noncomputable def dataWeight (R : Result (Data := Data) P E payload block L) (a : Carrier R) : ℝ :=
  R.terminal.weights (Sum.inr a.val)

theorem isOuter (R : Result (Data := Data) P E payload block L) : RootShadow.IsOuter (graph R) :=
  RootedDataRestriction.isOuter R.outerGraph _ R.model.endpoint.outer

theorem covered (R : Result (Data := Data) P E payload block L) :
    Covered (outer (graph R)) Finset.univ := by
  rw [RootedDataRestriction.outer_eq (graph R) (isOuter R)]
  exact RootedDataRestriction.covered R.outerGraph _ R.covered

theorem free (R : Result (Data := Data) P E payload block L)
    (hpos : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q) :
    RootedGraphPatterns.Free (RootedStrictComplete.rootedFamily P E payload block L) (graph R) :=
  RootedDataRestriction.free _ R.outerGraph _ (R.outer_free hpos)

theorem candidates (R : Result (Data := Data) P E payload block L) (a : Carrier R) :
    GuardedRootCode.candidates E (outer (graph R)) a =
      GuardedRootCode.candidates E R.outerGraph a.val := by
  rw [RootedDataRestriction.candidates_outer]
  exact RootedDataRestriction.candidates E R.outerGraph _ a

theorem rootWeight_nonneg (R : Result (Data := Data) P E payload block L) (i : Roots) :
    0 ≤ rootWeight R i := R.terminal.probability.1 (Sum.inl i)

theorem dataWeight_pos (R : Result (Data := Data) P E payload block L) (a : Carrier R) :
    0 < dataWeight R a := (mem_dataSupport _ a.val).mp a.property

theorem split_weights (R : Result (Data := Data) P E payload block L) :
    Sum.elim (rootWeight R) (fun a : Data => R.terminal.weights (Sum.inr a)) =
      R.terminal.weights := by
  funext a
  cases a <;> rfl

theorem edgePolynomial (R : Result (Data := Data) P E payload block L) :
    (graph R).edgePolynomial (Sum.elim (rootWeight R) (dataWeight R)) =
      R.outerGraph.edgePolynomial R.terminal.weights := by
  have h := RootedDataRestriction.edgePolynomial R.outerGraph _ (rootWeight R)
    (fun a : Data => R.terminal.weights (Sum.inr a)) R.terminal.weights_zero_off_support
  unfold graph dataWeight
  simpa only [split_weights] using h

theorem probability (R : Result (Data := Data) P E payload block L) :
    ProbabilityWeights (Sum.elim (rootWeight R) (dataWeight R)) := by
  apply RootedDataRestriction.probability _ (rootWeight R)
    (fun a : Data => R.terminal.weights (Sum.inr a)) R.terminal.weights_zero_off_support
  simpa only [split_weights] using R.terminal.probability

theorem mass (R : Result (Data := Data) P E payload block L) :
    (∑ a : Carrier R, dataWeight R a) = ∑ a : Data, R.terminal.weights (Sum.inr a) :=
  RootedDataRestriction.mass _ (fun a : Data => R.terminal.weights (Sum.inr a))
    R.terminal.weights_zero_off_support

theorem typeMass (R : Result (Data := Data) P E payload block L) (kind : Data → Kind) :
    (typePartition (fun a : Carrier R => kind a.val)).mass (dataWeight R) =
      (typePartition kind).mass (fun a : Data => R.terminal.weights (Sum.inr a)) :=
  RootedDataRestriction.typeMass _ kind _ R.terminal.weights_zero_off_support

theorem active_payload (R : Result (Data := Data) P E payload block L)
    (p : Carrier R) (hp : R.terminal.active = some p.val) (A : Kind)
    (hdecl : GuardedRootCode.candidates E R.outerGraph p.val = {A}) :
    GuardedRootCode.candidates E (outer (graph R)) p = {payload} := by
  rw [candidates]
  exact R.active_declared_payload p.val hp A hdecl

theorem score_of_active (R : Result (Data := Data) P E payload block L)
    (p : Carrier R) (hp : R.terminal.active = some p.val) :
    R.score = (graph R).edgePolynomial (Sum.elim (rootWeight R) (dataWeight R)) +
      R.coefficient * (dataWeight R p)^3 := by
  rw [edgePolynomial]
  simp only [OrdinaryDecoratedReduction.Result.score, Terminal.score, hp, dataWeight]

/-- Positive decorated gain forces an actual positive active location.
This handles both absent inner mass and an active location of zero weight. -/
theorem exists_positive_active_of_gain (R : Result (Data := Data) P E payload block L)
    (B : ℝ) (houter : (graph R).edgePolynomial (Sum.elim (rootWeight R) (dataWeight R)) ≤ B)
    (hgain : B < R.score) :
    ∃ p : Carrier R, R.terminal.active = some p.val := by
  rw [edgePolynomial] at houter
  cases hact : R.terminal.active with
  | none =>
      have heq : R.score = R.outerGraph.edgePolynomial R.terminal.weights := by
        simp only [OrdinaryDecoratedReduction.Result.score, Terminal.score, hact, add_zero]
      rw [heq] at hgain
      exact False.elim (not_lt_of_ge houter hgain)
  | some a =>
      have hpos : 0 < R.terminal.weights (Sum.inr a) := by
        by_contra hn
        have hz : R.terminal.weights (Sum.inr a) = 0 :=
          le_antisymm (le_of_not_gt hn) (R.terminal.probability.1 (Sum.inr a))
        have heq : R.score = R.outerGraph.edgePolynomial R.terminal.weights := by
          simp only [OrdinaryDecoratedReduction.Result.score, Terminal.score, hact,
            hz, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
        rw [heq] at hgain
        exact not_lt_of_ge houter hgain
      exact ⟨⟨a, (mem_dataSupport _ a).mpr hpos⟩, rfl⟩

end TuranUniversality.StructuralThree.OrdinaryDecoratedSupport
