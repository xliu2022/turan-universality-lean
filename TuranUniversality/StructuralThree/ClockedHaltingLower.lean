module

public import TuranUniversality.StructuralThree.CompletedOrdinaryLower
public import TuranUniversality.StructuralThree.PositiveInnerWitness
public import TuranUniversality.StructuralThree.ClockedReservoirLegality
public import TuranUniversality.StructuralThree.ClockedOrdinaryDensity
public import TuranUniversality.Computation.ClockedPrefixCompleteness
public import TuranUniversality.Effective.InputEncoding

/-!
# Strict ordinary density gain from genuine halting

A real halting computation constructs a full legal product-clocked
history. Its actual physical core has a positive zero-defect profile.
Finite diffuse reservoirs and a positive hom-free inner graph then give
ordinary finite graph witnesses with score strictly above the fixed macro
baseline. Every construction and legality premise is discharged below.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedHaltingLower

open Turing TuranUniversality.Computation Effective
open ClockedFixedParameters CylinderPhysicalModel

set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem roots_distinct (p : Parameters) : ∃ r s : p.Roots, r ≠ s := by
  apply Fintype.one_lt_card_iff.mp
  have h := p.thresholds.ambiguity.reference_size
  have hm := p.thresholds.ambiguity.kinds_pos
  unfold referenceErrorConstant at h
  omega

/-- Halting forces strict ordinary density excess for every fixed
admissible catalogue produced by the actual parameter construction. -/
theorem density_gt_of_wordHalts (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    p.theta < familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) := by
  obtain ⟨n, H, _, rows, h0, hlast, hstep, _, hprefix⟩ :=
    ClockedLocalSystem.exists_full_trace_of_halts (StatePadding.universalMachine p.padding)
      (tapeInput (encodeWord β)) (tapeInput_nonempty _) ((p.machine_correct β).mpr hβ)
  obtain ⟨m, hm, J, hJ, ht, hκ, _⟩ := PositiveInnerWitness.exists_bounded_positive_homFree β
  obtain ⟨r, s, hrs⟩ := roots_distinct p
  obtain ⟨w, hw, _⟩ := p.unique_positive_maximizer
  let C := ClockedPhysicalCore.presentation (StatePadding.universalMachine p.padding)
    rows h0 hlast hstep p.scalar p.modules false
  have hkind : C.kind payload = StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding) := by
    simp [C, ClockedPhysicalCore.presentation, CylinderPhysicalTyping.Labeling.presentation,
      CylinderPhysicalTyping.Labeling.kind, payload]
  let L := StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (StructuralClockedMachine.rules p.padding β)
  have hpositive : ∀ Q ∈ L, DecodedPositiveCertificates.Positive Q :=
    StructuralWindowCompiler.positive _ _ _ _
  have hfree : ∀ k : ℕ, ∀ K : RGraph
      (p.Roots ⊕ (Vertex H (n+2) ⊕ FiniteCompletedScore.Reservoir p.PhysicalKinds k)) 3,
      DecodedGuardedPatterns.Free (codePairs p.scalar.codes) p.scalar.rootBlock L
        (FiniteCompletedScore.presentation C k).graph K := by
    intro k K
    exact ClockedPhysicalCore.reservoir_rules_free (StatePadding.universalMachine p.padding)
      rows h0 hlast hstep (tapeInput (encodeWord β)) hprefix p.scalar p.modules false
      Prod.fst p.thresholds.ambiguity.roots_pos K
  have hzero : ∀ e, (C.relation e).defect profile = 0 :=
    ClockedPhysicalCore.presentation_profile_zero (StatePadding.universalMachine p.padding)
      rows h0 hlast hstep p.scalar p.modules false
  have hgain := CompletedOrdinaryLower.strict_of_zero_defect_core C payload
    (StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding))
    hkind r s hrs L hpositive hfree (decodeGraph (forbiddenCompiler β)) J ⟨0,hm⟩ hJ
    (fun _ : Fin m => (m : ℝ)⁻¹) ht profile
    (fun a => le_trans (by norm_num) (profile_ge_one a)) profile_payload hzero
    w hw.1 (fun A => hw.2.2.1 (Sum.inr A)) hκ
  rw [hw.2.1] at hgain
  exact hgain

/-- The strict direction uses the same actual fixed family as the
previous nonhalting upper bound and reservoir baseline. -/
theorem halting_density (β : BinaryWord) (hβ : WordHalts β) :
    ClockedOrdinaryUpper.theta < familyTuranDensity (ClockedOrdinaryUpper.family β) :=
  density_gt_of_wordHalts fixed β hβ

theorem density_strict_iff (β : BinaryWord) :
    ClockedOrdinaryUpper.theta < familyTuranDensity (ClockedOrdinaryUpper.family β) ↔ WordHalts β :=
  ⟨ClockedOrdinaryUpper.density_excess_halts β, halting_density β⟩

theorem density_eq_iff (β : BinaryWord) :
    familyTuranDensity (ClockedOrdinaryUpper.family β) = ClockedOrdinaryUpper.theta ↔ ¬ WordHalts β := by
  constructor
  · intro heq hβ
    have h := halting_density β hβ
    rw [heq] at h
    exact lt_irrefl _ h
  · exact ClockedOrdinaryDensity.nonhalting_density β

/-- A fixed algebraic threshold in `(3/4,1)` and an actual finite
ordinary family satisfy both literal halting-density equivalences.
Primitive recursiveness and the full extremal-space conclusions are
separate obligations, and are not asserted by this density theorem. -/
theorem actual_density_dichotomy :
    ∃ (θ : ℝ) (F : BinaryWord → Finset (FiniteGraph 3)),
      IsAlgebraic ℚ θ ∧ (3:ℝ)/4 < θ ∧ θ < 1 ∧
      (∀ β, familyTuranDensity (F β) = θ ↔ ¬ WordHalts β) ∧
      (∀ β, θ < familyTuranDensity (F β) ↔ WordHalts β) :=
  ⟨ClockedOrdinaryUpper.theta, ClockedOrdinaryUpper.family,
    ClockedOrdinaryUpper.theta_algebraic, ClockedOrdinaryUpper.theta_bounds.1,
    ClockedOrdinaryUpper.theta_bounds.2, density_eq_iff, density_strict_iff⟩

end TuranUniversality.StructuralThree.ClockedHaltingLower
