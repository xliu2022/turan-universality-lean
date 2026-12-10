module

public import TuranUniversality.StructuralThree.ClockedClosedCore
public import TuranUniversality.StructuralThree.ClockedCompletionLoss

/-! # Original completion loss at the actual halting density -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedHaltingLosses

open scoped BigOperators Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u v

theorem decorated_bound (p : Parameters) (β : BinaryWord) (A : History p β) :
    DecoratedUpperBound.{u} p β (densityScore p β) :=
  decorated_bound_of_completed p β A (densityScore p β) (macro_lt_densityScore p β A).le
    (completed_le_densityScore p β A)

theorem losses_le_deficit (p : Parameters) (β : BinaryWord) (A : History p β)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (G : RGraph (p.Roots ⊕ Data) 3) (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) :
    0 ≤ ClockedCompletionLoss.codeLoss p G x ∧
      ClockedCompletionLoss.codeLoss p G x ≤ ClockedCompletionLoss.normalizationLoss p G x ∧
      ClockedCompletionLoss.normalizationLoss p G x ≤ densityScore p β - G.edgePolynomial x :=
  ClockedCompletionLoss.losses_le_deficit p β (densityScore p β) (macro_lt_densityScore p β A).le
    (decorated_bound p β A) G hG x hx

/-- Original code and root-block completion loss vanishes on arbitrary
varying carriers, with the original probability weights unchanged. -/
theorem losses_tendsto_zero (p : Parameters) (β : BinaryWord) (A : History p β)
    {Index : Type v} {Data : Index → Type u} [∀ i, Fintype (Data i)] [∀ i, DecidableEq (Data i)]
    (G : ∀ i, RGraph (p.Roots ⊕ Data i) 3)
    (hG : ∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (G i))
    (x : ∀ i, p.Roots ⊕ Data i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))
    (l : Filter Index)
    (hs : Tendsto (fun i => (G i).edgePolynomial (x i)) l (𝓝 (densityScore p β))) :
    Tendsto (fun i => ClockedCompletionLoss.codeLoss p (G i) (x i)) l (𝓝 0) ∧
      Tendsto (fun i => ClockedCompletionLoss.normalizationLoss p (G i) (x i)) l (𝓝 0) := by
  have hdef : Tendsto (fun i => densityScore p β - (G i).edgePolynomial (x i)) l (𝓝 0) := by
    have hc : Tendsto (fun _ : Index => densityScore p β) l (𝓝 (densityScore p β)) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hs
  have hn : Tendsto (fun i => ClockedCompletionLoss.normalizationLoss p (G i) (x i)) l (𝓝 0) :=
    squeeze_zero (fun i => (ClockedCompletionLoss.loss_nonneg p (G i) (x i) (hx i).1).2)
      (fun i => (losses_le_deficit p β A (G i) (hG i) (x i) (hx i)).2.2) hdef
  exact ⟨squeeze_zero (fun i => (losses_le_deficit p β A (G i) (hG i) (x i) (hx i)).1)
    (fun i => (losses_le_deficit p β A (G i) (hG i) (x i) (hx i)).2.1) hn, hn⟩

end TuranUniversality.StructuralThree.ClockedHaltingLosses
