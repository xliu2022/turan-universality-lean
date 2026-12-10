module

public import TuranUniversality.Effective.ClockedRankCompiler
public import TuranUniversality.StructuralThree.ClockedPhaseObservables
public import TuranUniversality.StructuralThree.ClockedSuspensionTests
public import TuranUniversality.StructuralSuspension.PhaseTransfer

@[expose] public section

/-! # Full ordinary extremal-space and fixed-test transfer for the actual compiler

The literal jointly primitive-recursive rank compiler has the entire
ordinary three-uniform extremal space as its suspended image.  The two
actual fixed tests satisfy the individual-coordinate formula.  The actual
halting phase images and their full inner-space homeomorphisms therefore
survive in every rank, without imposing a further suspension hypothesis.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  ClockedCompletedUpper TuranUniversality.Computation Effective
  StructuralSuspension StructuralSuspension.SuspensionProfiles
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

theorem Parameters.suspension_extremal_eq_image (p : Parameters) (β : BinaryWord) (s : ℕ) :
    SetFamily.extremalProfiles (ClockedRankCompiler.family p (s+3) β) =
      profileMap s '' SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) := by
  rw [ClockedRankCompiler.family_add]
  exact extremalProfiles_eq_image _ s (ClockedRankCompiler.base_has_edges p β)
    p.theta_gt_three_quarters (ClockedRankCompiler.base_density_lower p β)

/-- This homeomorphism concerns all ordinary extremizers, including any
not yet classified into the two halting phase images. -/
noncomputable def Parameters.suspensionExtremalHomeomorph (p : Parameters)
    (β : BinaryWord) (s : ℕ) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ≃ₜ
      SetFamily.extremalProfiles (ClockedRankCompiler.family p (s+3) β) :=
  (extremalHomeomorph _ s (ClockedRankCompiler.base_has_edges p β)
    p.theta_gt_three_quarters (ClockedRankCompiler.base_density_lower p β)).trans
    (Homeomorph.setCongr (by rw [ClockedRankCompiler.family_add]))

noncomputable def Parameters.suspendedTest (p : Parameters) (s : ℕ) (b : Bool) :
    FiniteGraph (s+3) := suspensionTest s (p.finiteTest b)

/-- Both individual ordinary test coordinates are multiplied by the
same explicitly positive coefficient. -/
theorem Parameters.suspension_test_coordinate (p : Parameters) (s : ℕ)
    (W : SetFamily.Profile 3) (hW : SetFamily.IsLimitProfile W) (b : Bool) :
    profileMap s W (p.suspendedTest s b) =
      separatorFactor s (Fintype.card p.Roots+3) * W (p.finiteTest b) := by
  rw [Parameters.suspendedTest,profileMap_suspension s W hW (p.finiteTest b)
    (p.finiteTest_noExactTransversal b) (p.finiteTest_noIsolates b),p.finiteTest_order]
  rfl

theorem Parameters.suspension_fixed_coordinates (p : Parameters) (s : ℕ)
    (W : SetFamily.Profile 3) (hW : SetFamily.IsLimitProfile W) :
    (profileMap s W (p.suspendedTest s false),profileMap s W (p.suspendedTest s true)) =
      (separatorFactor s (Fintype.card p.Roots+3) * W (p.finiteTest false),
        separatorFactor s (Fintype.card p.Roots+3) * W (p.finiteTest true)) := by
  exact Prod.ext (p.suspension_test_coordinate s W hW false)
    (p.suspension_test_coordinate s W hW true)

noncomputable def Parameters.suspendedPhaseImage (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) (s : ℕ) :
    Set (SetFamily.Profile (s+3)) := profileMap s '' p.phaseImage β A phase w

theorem Parameters.suspendedPhaseImage_extremal (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w)
    (s : ℕ) :
    p.suspendedPhaseImage β A phase w s ⊆
      SetFamily.extremalProfiles (ClockedRankCompiler.family p (s+3) β) := by
  rw [p.suspension_extremal_eq_image β s]
  exact Set.image_mono (p.phaseMap_extremal_image β A phase w hw hmax)

noncomputable def Parameters.suspendedMaximizerPhaseHomeomorph (p : Parameters)
    (β : BinaryWord) (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w)
    (hmax : ∀ q, ProbabilityWeights q → completedScore p A phase q ≤ completedScore p A phase w)
    (s : ℕ) :
    SetFamily.extremalProfiles (innerFamily β) ≃ₜ p.suspendedPhaseImage β A phase w s :=
  (p.maximizerPhaseHomeomorph β A phase w hw hmax).trans
    (compactPhaseHomeomorph (ClockedOrdinaryCompiler.family p β) s
      (p.theta_gt_three_quarters.trans_le (ClockedRankCompiler.base_density_lower p β))
      (p.phaseImage β A phase w) (p.phaseImage_compact β A phase w)
      (p.phaseMap_extremal_image β A phase w hw hmax))

theorem Parameters.suspendedPhaseImage_compact (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) (s : ℕ) :
    IsCompact (p.suspendedPhaseImage β A phase w s) :=
  (p.phaseImage_compact β A phase w).image (continuous_profileMap s)

theorem Parameters.suspendedPhaseImage_nonempty (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) (s : ℕ) :
    (p.suspendedPhaseImage β A phase w s).Nonempty :=
  (p.phaseImage_nonempty β A phase w).image _

theorem Parameters.suspendedPhaseMap_coordinates (p : Parameters) (β : BinaryWord)
    (A : p.History β) (phase : Bool)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ)
    (hw : ProbabilityWeights w) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.freeLimitProfiles (innerFamily β : Set (FiniteGraph 3))) (s : ℕ) :
    (profileMap s (p.phaseMap β A phase w W) (p.suspendedTest s false),
      profileMap s (p.phaseMap β A phase w W) (p.suspendedTest s true)) =
    if phase then (0,separatorFactor s (Fintype.card p.Roots+3) *
      (p.historyLabeling β A).phaseAmplitude phase w)
    else (separatorFactor s (Fintype.card p.Roots+3) *
      (p.historyLabeling β A).phaseAmplitude phase w,0) := by
  rw [p.suspension_fixed_coordinates s (p.phaseMap β A phase w W)
    (p.phaseMap_free β A phase w hw W hW).1]
  have hc := p.phaseMap_test_coordinates β A phase w hw W hW
  cases phase
  · simp only [Bool.not_false] at hc
    rw [hc.1,hc.2,mul_zero]
    rfl
  · simp only [Bool.not_true] at hc
    rw [hc.1,hc.2,mul_zero]
    rfl

end TuranUniversality.StructuralThree.ClockedFixedParameters
