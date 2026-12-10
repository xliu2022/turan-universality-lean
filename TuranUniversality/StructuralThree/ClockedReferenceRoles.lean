module

public import TuranUniversality.StructuralThree.ClockedSampledHeavyClasses
public import TuranUniversality.StructuralThree.ClockedCandidateBaseline
public import TuranUniversality.StructuralThree.CompletedRolePattern

/-!
# A fixed reference role assignment on the unchanged original carrier

Macroscopic classes use their reference core-or-neutral name.  All other
data vertices use their original singleton candidate kind, with the
neutral convention at ambiguous points.  The distinguished endpoint
class maps to precisely the payload role, preserving the whole inner graph.
-/

@[expose] public section

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedReferenceRoles

open scoped BigOperators Classical
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  RootedGraphSplit ClassRepresentativeSampling ClockedIndependentSamples ClockedSampledHeavyClasses

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label)) (t : ℝ)
  {β : BinaryWord} (A : History p β)
  (e : ↥(macroClasses p H x c S t) ≃ (Core A ⊕ Unit))

def slotRole : Core A ⊕ Unit → Core A ⊕ p.PhysicalKinds :=
  Sum.map id (fun _ => StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding))

theorem slotRole_injective : Function.Injective (slotRole p A) :=
  Function.injective_id.sumMap (fun a b _ => Subsingleton.elim a b)

@[simp] theorem slotRole_payload_iff (s : Core A ⊕ Unit) :
    slotRole p A s = Sum.inl CylinderPhysicalModel.payload ↔
      s = Sum.inl CylinderPhysicalModel.payload := by
  cases s <;> simp [slotRole]

def dataRole (a : Data) : Core A ⊕ p.PhysicalKinds :=
  if h : classMap p H c a ∈ macroClasses p H x c S t then
    slotRole p A (e ⟨classMap p H c a,h⟩)
  else Sum.inr (ClockedCandidateBaseline.kind p H a)

def role : p.Roots ⊕ Data → ProfileCoord A := Sum.map id (dataRole p H x c S t A e)

@[simp] theorem role_root (r : p.Roots) : role p H x c S t A e (.inl r) = .inl r := rfl
@[simp] theorem role_data (a : Data) : role p H x c S t A e (.inr a) =
    .inr (dataRole p H x c S t A e a) := rfl

theorem dataRole_of_macro (a : Data) (ha : classMap p H c a ∈ macroClasses p H x c S t) :
    dataRole p H x c S t A e a = slotRole p A (e ⟨classMap p H c a,ha⟩) :=
  dite_eq_left ha

theorem dataRole_of_not_macro (a : Data) (ha : classMap p H c a ∉ macroClasses p H x c S t) :
    dataRole p H x c S t A e a = .inr (ClockedCandidateBaseline.kind p H a) :=
  dite_eq_right ha

theorem dataRole_of_declared_nonmacro (a : Data)
    (ha : classMap p H c a ∉ macroClasses p H x c S t) (k : p.PhysicalKinds)
    (hk : GuardedRootCode.candidates (codePairs p.scalar.codes) H a = {k}) :
    dataRole p H x c S t A e a = .inr k := by
  rw [dataRole_of_not_macro p H x c S t A e a ha,ClockedCandidateBaseline.kind_of_declared p H a k hk]

theorem dataRole_eq_of_class_eq_of_macro (a b : Data)
    (ha : classMap p H c a ∈ macroClasses p H x c S t)
    (hab : classMap p H c a = classMap p H c b) :
    dataRole p H x c S t A e a = dataRole p H x c S t A e b := by
  have hb : classMap p H c b ∈ macroClasses p H x c S t := hab ▸ ha
  rw [dataRole_of_macro p H x c S t A e a ha,dataRole_of_macro p H x c S t A e b hb]
  congr 2
  exact Subtype.ext hab

theorem role_eq_of_class_eq_of_macro (a b : Data)
    (ha : classMap p H c a ∈ macroClasses p H x c S t)
    (hab : classMap p H c a = classMap p H c b) :
    role p H x c S t A e (.inr a) = role p H x c S t A e (.inr b) :=
  congrArg Sum.inr (dataRole_eq_of_class_eq_of_macro p H x c S t A e a b ha hab)

variable (j₀ : ↥(macroClasses p H x c S t)) (hj₀ : j₀.val = none)
  (he₀ : e j₀ = Sum.inl CylinderPhysicalModel.payload)

include hj₀ he₀ in
theorem dataRole_payload_iff (a : Data) :
    dataRole p H x c S t A e a = Sum.inl CylinderPhysicalModel.payload ↔ a ∈ endpointData H := by
  constructor
  · intro h
    by_cases ha : classMap p H c a ∈ macroClasses p H x c S t
    · rw [dataRole_of_macro p H x c S t A e a ha,slotRole_payload_iff] at h
      have hh : (⟨classMap p H c a,ha⟩ : ↥(macroClasses p H x c S t)) = j₀ :=
        e.injective (h.trans he₀.symm)
      exact (JoinedClassPartition.join_eq_none _ _ a).mp ((congrArg Subtype.val hh).trans hj₀)
    · rw [dataRole_of_not_macro p H x c S t A e a ha] at h
      exact (Sum.inr_ne_inl h).elim
  · intro ha
    have hj : classMap p H c a = j₀.val :=
      ((JoinedClassPartition.join_eq_none _ _ a).mpr ha).trans hj₀.symm
    have hm : classMap p H c a ∈ macroClasses p H x c S t := hj ▸ j₀.property
    rw [dataRole_of_macro p H x c S t A e a hm]
    have he : (⟨classMap p H c a,hm⟩ : ↥(macroClasses p H x c S t)) = j₀ := Subtype.ext hj
    rw [he,he₀]
    rfl

include hj₀ he₀ in
theorem payload_iff (v : p.Roots ⊕ Data) :
    role p H x c S t A e v = Sum.inr (Sum.inl CylinderPhysicalModel.payload) ↔
      v ∈ (endpointData H).image Sum.inr := by
  cases v with
  | inl r => simp
  | inr a =>
    simpa only [role_data,Sum.inr.injEq,Finset.mem_image,Sum.inr.injEq,exists_eq_right] using
      dataRole_payload_iff p H x c S t A e j₀ hj₀ he₀ a

theorem role_samplePoint (N : ℕ) (hx : ProbabilityWeights x) (a₀ : Data)
    (ω : Slot S N → Data) (hω : Supported p H x c S N a₀ ω) (ht : 0 < t)
    (j : ↥(macroClasses p H x c S t)) :
    role p H x c S t A e (.inr (samplePoint p H x c S N ω t j)) = .inr (slotRole p A (e j)) := by
  have hc := samplePoint_class p H x c S N hx a₀ ω hω t ht j
  have hm : classMap p H c (samplePoint p H x c S N ω t j) ∈ macroClasses p H x c S t := hc ▸ j.property
  rw [role_data,dataRole_of_macro p H x c S t A e _ hm]
  have hj : (⟨classMap p H c (samplePoint p H x c S N ω t j),hm⟩ : ↥(macroClasses p H x c S t)) = j :=
    Subtype.ext hc
  rw [hj]

def outerTemplate (phase : Bool) : RGraph (p.Roots ⊕ Data) 3 :=
  (CompletedRolePattern.pattern (presentation p A phase)).graph (role p H x c S t A e)

theorem outerTemplate_isOuter (phase : Bool) : RootShadow.IsOuter (outerTemplate p H x c S t A e phase) := by
  let ρ := role p H x c S t A e
  let ix : p.Roots ⊕ Data → p.Roots ⊕ Data := id
  have hh := CompletedRolePattern.graph_eq_pattern (presentation p A phase) ρ ix
    (fun a b h => congrArg Prod.snd h)
  change RootShadow.IsOuter ((CompletedRolePattern.pattern (presentation p A phase)).graph ρ)
  rw [← hh]
  intro q hq
  have hq' := (RGraph.mem_inverseImage _ _ q).mp hq
  obtain ⟨r,hr⟩ := SaturatedReservoirExtension.isOuter (presentation p A phase) Prod.fst _ hq'.2
  obtain ⟨v,hv,hvr⟩ := Finset.mem_image.mp hr
  cases v with
  | inl s => exact ⟨s,hv⟩
  | inr a =>
    change CompletedRolePattern.realize (.inr (dataRole p H x c S t A e a))
      (Sum.inr a : p.Roots ⊕ Data) = .inl r at hvr
    cases hrole : dataRole p H x c S t A e a <;>
      simp only [hrole,CompletedRolePattern.realize,Sum.inr_ne_inl] at hvr

end TuranUniversality.StructuralThree.ClockedReferenceRoles
