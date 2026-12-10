module

public import TuranUniversality.StructuralThree.ActualDecoratedAmbiguityDeletion
public import TuranUniversality.StructuralThree.StructuralDecoratedCylinder
public import TuranUniversality.StructuralThree.RootedDataEmbedding

@[expose] public section

/-! # Actual structural rules discharge the retained-score hypothesis

On a covered carrier, restricting to singleton-declared vertices preserves
every original finite forbidden pattern. The seven actual module estimates
then bound that induced graph by the actual macro polynomial. This connects
the raw ambiguity deletion theorem to the compiled structural family; no
saturated presentation is assumed.
-/

namespace TuranUniversality.StructuralThree.StructuralAmbiguityDeletion

open scoped BigOperators
open Weighted StructuralPhysicalTypes RootedGraphSplit DecodedMatchingExtraction
  StructuralActualScore ActualDecoratedAmbiguityDeletion

universe u v w a
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Declared : Type w} [Fintype Declared] [DecidableEq Declared]
  {Amb : Type a} [Fintype Amb] [DecidableEq Amb]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (S : ScalarData Roots (Kind State terminal) Module)
  (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
  (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
  (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free
    (StructuralLocalCompiler.rootedFamily terminal initial seed P (codePairs S.codes) S.rootBlock) G)
  (hcover : Covered (outer G) Finset.univ)
  (kind : Declared → Kind State terminal)
  (hdecl : ∀ d, GuardedRootCode.candidates (codePairs S.codes) (outer G) (Sum.inl d) = {kind d})

include hmodules houter hG hcover hdecl in
/-- Every retained term is the score of an actual induced declared graph.
The root, code and seven one-root bounds are all proved from its rules. -/
theorem retained_score_le_phi (z : Roots → ℝ) (x : Declared → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) :
    G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ : Amb => 0))) ≤
      S.phi z ((typePartition kind).mass x) := by
  let f : Declared ↪ Declared ⊕ Amb := Function.Embedding.inl
  let H := RootedDataEmbedding.graph G f
  have ho : RootShadow.IsOuter H := RootedDataEmbedding.isOuter G f houter
  have hf : RootedGraphPatterns.Free
      (StructuralLocalCompiler.rootedFamily terminal initial seed P (codePairs S.codes) S.rootBlock) H :=
    RootedDataEmbedding.free _ G f hG
  have hc : Covered (outer H) Finset.univ := by
    rw [RootedDataRestriction.outer_eq H ho]
    apply RootedDataEmbedding.covered G f Finset.univ
    · simpa only [RootedDataRestriction.outer_eq G houter] using hcover
    · intro d
      exact Finset.mem_univ _
  have hd : ∀ d, GuardedRootCode.candidates (codePairs S.codes) (outer H) d = {kind d} := by
    intro d
    rw [RootedDataEmbedding.candidates_outer]
    exact hdecl d
  have heq : H.edgePolynomial (Sum.elim z x) =
      G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ : Amb => 0))) := by
    apply RootedDataEmbedding.edgePolynomial G f z (Sum.elim x (fun _ => 0))
    intro d hd
    cases d with
    | inl d => exact False.elim (hd ⟨d, rfl⟩)
    | inr b => rfl
  rw [← heq]
  have h := StructuralDecoratedCylinder.outer_score_le_macro terminal initial seed P
    (codePairs S.codes) S.rootBlock H ho hf hc kind hd z x hz hx
  rwa [macro_eq_phi terminal initial seed S hmodules] at h

variable [Nonempty (Roots ⊕ Kind State terminal)]

include hmodules houter hG hcover hdecl in
/-- The full actual decorated deletion theorem, with the structural
retained-score input discharged from the finite compiled grammar. -/
theorem deletion_gain (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs S.codes) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (κ u : ℝ)
    (active : Option (Declared ⊕ Amb))
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hu : 0 ≤ u) (huε : u ≤ 1/6-ε) (hκ : κ ≤ u)
    (hmass : rootMass z + ((∑ d, x d) + ∑ b, a b) = 1)
    (hnear : S.macroMaximum - 1/(Fintype.card Roots : ℝ)^3 ≤ score G κ active z x a) :
    (∑ b, a b) < 1 ∧
      ProbabilityWeights (PhysicalDeletionPolynomial.deletedWeights (Amb := Amb) z x (∑ b, a b)) ∧
      -S.ambiguityGap * Real.log (1-∑ b, a b) ≤
        deletedScore G κ active z x (∑ b, a b) - score G κ active z x a ∧
      S.ambiguityGap * (∑ b, a b) ≤ -S.ambiguityGap * Real.log (1-∑ b, a b) ∧
      score G κ active z x a ≤ deletedScore G κ active z x (∑ b, a b) := by
  apply ActualDecoratedAmbiguityDeletion.deletion_gain S G kind ε L h houter hamb
    (retained_score_le_phi terminal initial seed P S hmodules G houter hG hcover kind hdecl)
    z x a κ u active hz hx ha hu huε hκ hmass hnear

end TuranUniversality.StructuralThree.StructuralAmbiguityDeletion
