module

public import TuranUniversality.StructuralThree.ClockedArrayTransport
public import TuranUniversality.StructuralThree.ReservoirCoreTransport
public import TuranUniversality.StructuralThree.ClockedRoleProfiles

@[expose] public section

/-! # A named-array isomorphism transports all actual reservoir templates

The neutral slot is the only neutral-typed named point.  A type-preserving
array isomorphism fixes it and induces a true core equivalence.  Keeping
the exterior reservoir types fixed then preserves every completed edge,
including its full multiset role-pattern interpretation.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedReservoirArrayTransport

open Weighted TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

universe u v
variable (p : Parameters) {β β' : BinaryWord} (A : History p β) (B : History p β')

theorem core_kind_ne_neutral (a : Core A) :
    ClockedFiniteArray.kind p A (.inl a) ≠
      StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding) := by
  change (ClockedFiniteArray.labeling p A).kind a ≠ _
  rcases a with c | c | c | i <;>
    simp [CylinderPhysicalTyping.Labeling.kind,StructuralPhysicalTypes.master,
      StructuralPhysicalTypes.horizontal,StructuralPhysicalTypes.output,
      StructuralPhysicalTypes.payload,StructuralPhysicalTypes.phase,StructuralPhysicalTypes.neutral]
  split_ifs <;> simp

theorem kind_neutral_iff (a : ClockedFiniteArray.Slot p A) :
    ClockedFiniteArray.kind p A a =
      StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding) ↔ a = .inr () := by
  cases a with
  | inl a => simp [core_kind_ne_neutral p A a]
  | inr u => cases u; simp [ClockedFiniteArray.kind]

variable (f : ClockedFiniteArray.Slot p A ≃ ClockedFiniteArray.Slot p B)
  (hk : ∀ a,ClockedFiniteArray.kind p B (f a) = ClockedFiniteArray.kind p A a)

include hk in
theorem neutral_fixed : f (.inr ()) = .inr () := by
  apply (kind_neutral_iff p B _).mp
  rw [hk]
  rfl

include hk in
theorem exists_core_image (a : Core A) : ∃ b : Core B,f (.inl a) = .inl b := by
  cases h : f (.inl a) with
  | inl b => exact ⟨b,rfl⟩
  | inr u =>
    cases u
    have he := f.injective (h.trans (neutral_fixed p A B f hk).symm)
    cases he

def coreMap (a : Core A) : Core B := Classical.choose (exists_core_image p A B f hk a)

theorem coreMap_inl (a : Core A) : f (.inl a) = .inl (coreMap p A B f hk a) :=
  Classical.choose_spec (exists_core_image p A B f hk a)

def coreEquiv : Core A ≃ Core B :=
  Equiv.ofBijective (coreMap p A B f hk) (by
    constructor
    · intro a b h
      apply Sum.inl_injective
      apply f.injective
      rw [coreMap_inl p A B f hk a,coreMap_inl p A B f hk b,h]
    · intro b
      obtain ⟨v,hv⟩ := f.surjective (.inl b)
      cases v with
      | inl a =>
        exact ⟨a,Sum.inl.inj ((coreMap_inl p A B f hk a).symm.trans hv)⟩
      | inr u =>
        cases u
        rw [neutral_fixed p A B f hk] at hv
        cases hv)

@[simp] theorem coreEquiv_inl (a : Core A) : f (.inl a) = .inl (coreEquiv p A B f hk a) :=
  coreMap_inl p A B f hk a

theorem core_kind (phase phase' : Bool) (a : Core A) :
    (ClockedCompletedUpper.presentation p B phase').kind (coreEquiv p A B f hk a) =
      (ClockedCompletedUpper.presentation p A phase).kind a := by
  have h := hk (.inl a)
  rw [coreEquiv_inl p A B f hk a] at h
  exact h

variable (phase phase' : Bool)
  (hbit : ∀ e a b,ClockedFiniteArray.entry p B phase' e (f a) (f b) =
    ClockedFiniteArray.entry p A phase e a b)

include hbit in
theorem core_incidence (e : Fin 7) (a b : Core A) :
    (coreEquiv p A B f hk a,coreEquiv p A B f hk b) ∈
        ((ClockedCompletedUpper.presentation p B phase').relation e).incidence ↔
      (a,b) ∈ ((ClockedCompletedUpper.presentation p A phase).relation e).incidence := by
  have hh := ModuleRelation.incidence_map_iff_of_bits
    (ClockedFiniteArray.kind p A) (ClockedFiniteArray.kind p B)
    ((ClockedFiniteArray.presentation p A phase).relation e)
    ((ClockedFiniteArray.presentation p B phase').relation e) f hk (hbit e) (.inl a) (.inl b)
  rw [coreEquiv_inl p A B f hk a,coreEquiv_inl p A B f hk b] at hh
  simpa [ClockedFiniteArray.presentation,SaturatedReservoirExtension.incidence_iff] using hh

variable {Extra : Type u} [Fintype Extra] [DecidableEq Extra]

include hbit in
theorem extension_graph_inverseImage (k : Extra → p.PhysicalKinds) :
    (SaturatedReservoirExtension.presentation (ClockedCompletedUpper.presentation p B phase') k).graph.inverseImage
      (Sum.map id (Sum.map (coreEquiv p A B f hk) id)) =
        (SaturatedReservoirExtension.presentation (ClockedCompletedUpper.presentation p A phase) k).graph :=
  ReservoirCoreTransport.graph_inverseImage
    (ClockedCompletedUpper.presentation p A phase) (ClockedCompletedUpper.presentation p B phase')
    (coreEquiv p A B f hk) (core_kind p A B f hk phase phase')
    (core_incidence p A B f hk phase phase' hbit) k

def roleEquiv : ProfileCoord A ≃ ProfileCoord B :=
  ReservoirCoreTransport.roleEquiv (coreEquiv p A B f hk)

variable {V : Type v} [Fintype V] [DecidableEq V]

include hbit in
theorem pattern_graph_eq (ρ : V → ProfileCoord A) :
    (p.historyRolePattern β' B phase').graph (roleEquiv p A B f hk ∘ ρ) =
      (p.historyRolePattern β A phase).graph ρ :=
  ReservoirCoreTransport.pattern_graph_eq
    (ClockedCompletedUpper.presentation p A phase) (ClockedCompletedUpper.presentation p B phase')
    (coreEquiv p A B f hk) (core_kind p A B f hk phase phase')
    (core_incidence p A B f hk phase phase' hbit) ρ

end TuranUniversality.StructuralThree.ClockedReservoirArrayTransport
