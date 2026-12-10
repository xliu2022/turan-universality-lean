module

public import TuranUniversality.StructuralThree.PhaseTestOuter
public import TuranUniversality.StructuralThree.CylinderReservoirPhase

@[expose] public section

/-! # A phase test can use only its actual payload and matching port -/

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CylinderPhysicalModel CylinderPhysicalTyping DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
  (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
  (phase : Bool) (inner : RGraph (Vertex H W) 3)
  {Extra : Type w} [Fintype Extra] [DecidableEq Extra]
  (extraKind : Extra → StructuralPhysicalTypes.Kind State terminal) (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph
  (SaturatedReservoirExtension.presentation (L.presentation S hmodules phase inner) extraKind)

include hq in
theorem payload_relation_port (e : Fin 7) (he : e = 4 ∨ e = 5 ∨ e = 6)
    {a b : Vertex H W ⊕ Extra}
    (ha : GuardedRootCode.candidates (codePairs S.codes) G a = {StructuralPhysicalTypes.payload terminal})
    (hb : GuardedRootCode.candidates (codePairs S.codes) G b = {StructuralPhysicalTypes.phase terminal})
    (hr : Relation S.rootBlock G (some e) a b) :
    a = corePayload ∧ b = corePhasePort (phasePermutation phase e 0) := by
  obtain ⟨i,hai,hbi⟩ := phase_of_relation L S hmodules phase inner extraKind hq e he
    ⟨_,by simp [StructuralPhaseRules.leftTypes],ha⟩ ⟨_,by simp,hb⟩ hr
  have hkind := kind_eq_of_declared L S hmodules phase inner extraKind hq ha
  rw [hai] at hkind
  change L.kind (phaseSource i) = StructuralPhysicalTypes.payload terminal at hkind
  have hs := (L.kind_payload_iff (phaseSource i)).mp hkind
  have hi : i = 0 := phaseSource_injective (hs.trans (by rfl : payload = phaseSource (H:=H) (W:=W) 0))
  subst i
  exact ⟨hai,hbi⟩

end TuranUniversality.StructuralThree.CylinderReservoirLegality

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted TuranUniversality.Computation CylinderPhysicalModel CylinderPhysicalTyping
  CylinderReservoirLegality

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000

universe u
variable {Extra : Type u} [Fintype Extra] [DecidableEq Extra]
variable (p : Parameters) {H W : ℕ} [NeZero W]
  (L : Labeling (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) H W)
  (phase : Bool) (inner : RGraph (Vertex H W) 3) (extraKind : Extra → p.PhysicalKinds)

noncomputable abbrev reservoirPhasePresentation :=
  SaturatedReservoirExtension.presentation (L.presentation p.scalar p.modules phase inner) extraKind

/-- Any ordinary homomorphism forces the test phase to equal the real
physical phase, and identifies the individual active payload and port. -/
theorem Parameters.test_hom_phase_support (β : BinaryWord) (b : Bool)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β)
      (reservoirPhasePresentation p L phase inner extraKind).graph)
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ (Vertex H W ⊕ Extra))
    (hf : (p.test b).IsHom (reservoirPhasePresentation p L phase inner extraKind).graph f) :
    b = phase ∧ f (Sum.inr 0) = Sum.inr corePayload ∧
      f (Sum.inr 1) = Sum.inr (corePhasePort (if phase then 1 else 0)) := by
  obtain ⟨_,d,hd,hk,hsel,hg⟩ := p.test_hom_pins β b _ hG f hf
  have hq := p.thresholds.ambiguity.roots_pos
  have h0 := hk 0
  have h1 := hk 1
  obtain ⟨hpay,hport⟩ := payload_relation_port L p.scalar p.modules phase inner extraKind hq
    (testModule b) (by cases b <;> simp [testModule]) h0 h1 hsel
  obtain ⟨_,hshared⟩ := payload_relation_port L p.scalar p.modules phase inner extraKind hq
    6 (by simp) h0 h1 hg
  have hperm := corePhasePort_injective (hport.symm.trans hshared)
  have hphase : b = phase := by
    cases b <;> cases phase <;> simp_all [testModule, phasePermutation]
  refine ⟨hphase, (hd 0).trans (congrArg Sum.inr hpay), ?_⟩
  have hh := (hd 1).trans (congrArg Sum.inr hshared)
  cases phase <;> simpa [phasePermutation] using hh

theorem Parameters.wrong_test_homFree (β : BinaryWord)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β)
      (reservoirPhasePresentation p L phase inner extraKind).graph) :
    (p.test (!phase)).HomFree (reservoirPhasePresentation p L phase inner extraKind).graph := by
  rintro ⟨f,hf⟩
  have hh := (p.test_hom_phase_support L phase inner extraKind β (!phase) hG f hf).1
  cases phase <;> cases hh

end TuranUniversality.StructuralThree.ClockedFixedParameters
