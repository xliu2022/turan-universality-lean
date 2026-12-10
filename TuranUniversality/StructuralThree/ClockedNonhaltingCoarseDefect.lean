module

public import TuranUniversality.StructuralThree.ClockedNonhaltingDefect
public import TuranUniversality.StructuralThree.ClockedMacroResultMargins

@[expose] public section

/-! # Nonhalting defect loss with an optional active decoration

An absent inner decoration is represented by coefficient zero at a real
payload vertex. Such a vertex is proved to exist from the actual near-macro
candidate mass. Thus zero-inner terminal outcomes satisfy the same actual
physical-defect bound as outcomes with a surviving active payload.
-/

namespace TuranUniversality.StructuralThree.ClockedNonhaltingCoarseDefect

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit ActualDeclaredNormalization

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (kind : Data → p.PhysicalKinds)
  (hdecl : ∀ a,GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {kind a})
  (z : p.Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (active : Option Data)
  (hp : ProbabilityWeights (Sum.elim z x)) (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)

include houter hG hcover hp hκ in
theorem exists_payload_of_near
    (hnear : p.scalar.macroMaximum-ClockedMacroResultMargins.threshold p ≤ coarseScore G κ active z x) :
    ∃ a : Data,GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a =
      {payload (StructuralClockedMachine.terminal p.padding)} := by
  have hm := (ClockedMacroResultMargins.covered_margins_of_near p β G houter hG hcover
    z x κ active hp hκ hnear).2 (payload (StructuralClockedMachine.terminal p.padding))
  have hq : (0:ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have hmpos : 0 < ActualCandidateMass.mass (codePairs p.scalar.codes) G
      (fun C => C = {payload (StructuralClockedMachine.terminal p.padding)}) x :=
    lt_trans (by positivity) hm
  obtain ⟨a,ha,_⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ => hp.1 (.inr a))).mp hmpos
  refine ⟨a,?_⟩
  rw [RootedDataRestriction.candidates_outer]
  exact (Finset.mem_filter.mp ha).2

include hβ houter hG hcover hdecl hp hκ in
theorem losses_le_deficit
    (hactive : ∀ a,active = some a →
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a =
        {payload (StructuralClockedMachine.terminal p.padding)})
    (hnear : p.scalar.macroMaximum-ClockedMacroResultMargins.threshold p ≤ coarseScore G κ active z x) :
    (ClockedDeclaredMargins.gamma p/2)*ClockedNonhaltingDefect.defect p β G hG hcover x ≤
      p.scalar.macroMaximum-coarseScore G κ active z x := by
  cases ha : active with
  | some a =>
    have h := (ClockedNonhaltingDefect.losses_le_deficit p β hβ G hG hcover houter kind hdecl
      z x a κ hp hκ (hactive a ha) (by
        simpa only [coarseScore,ha,StructuralDecoratedCylinder.score,ClockedMacroResultMargins.threshold] using hnear)).1
    simpa only [coarseScore,ha,StructuralDecoratedCylinder.score] using h
  | none =>
    obtain ⟨a,hpay⟩ := exists_payload_of_near p β G houter hG hcover z x κ active hp hκ hnear
    have h := (ClockedNonhaltingDefect.losses_le_deficit p β hβ G hG hcover houter kind hdecl
      z x a 0 hp (ClockedCompletedUpper.innerCoefficient_pos β).le hpay (by
        simpa only [coarseScore,ha,StructuralDecoratedCylinder.score,zero_mul,add_zero,
          ClockedMacroResultMargins.threshold] using hnear)).1
    simpa only [coarseScore,ha,StructuralDecoratedCylinder.score,zero_mul,add_zero] using h

end TuranUniversality.StructuralThree.ClockedNonhaltingCoarseDefect
