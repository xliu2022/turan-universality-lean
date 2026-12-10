module

public import TuranUniversality.StructuralThree.PhaseTestSupport
public import TuranUniversality.StructuralThree.SaturatedPairEdges
public import TuranUniversality.StructuralThree.OrdinaryFrameDensity

@[expose] public section

/-! # Every correctly placed phase test is a genuine ordinary homomorphism -/

namespace TuranUniversality.StructuralThree.OrdinaryPhaseTests

open Weighted

set_option backward.isDefEq.respectTransparency false

universe u v w t c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem saturated_hom (P : SaturatedPresentation S Data Components)
    (A : Fin 3 → Kinds) (hA : Function.Injective A)
    (baseline selected shared : Roots) (hbase : S.rootBlock baseline = none)
    (d : Fin 3 → Data) (hkind : ∀ i, P.kind (d i) = A i)
    (hsel : {Sum.inl selected,Sum.inr (d 0),Sum.inr (d 1)} ∈ P.graph.edges)
    (hshared : {Sum.inl shared,Sum.inr (d 0),Sum.inr (d 1)} ∈ P.graph.edges)
    (f : Roots ⊕ Fin 3 → Roots ⊕ Data)
    (hroot : ∀ r, f (Sum.inl r) = Sum.inl r)
    (hdata : ∀ i, f (Sum.inr i) = Sum.inr (d i)) :
    (graph S.codes A baseline selected shared).IsHom P.graph f := by
  have hframe : (OrdinaryCodeFrame.graph S.codes A).IsHom P.graph f :=
    OrdinaryCodeFrame.saturated_hom_of_correct_slots P A f (by
      intro a
      cases a with
      | inl r => rw [hroot]; rfl
      | inr i => rw [hdata]; exact hkind i)
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact hframe e he
  · rcases Finset.mem_union.mp he with he | he
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
      have hne : P.kind (d i) ≠ P.kind (d j) := by
        rw [hkind,hkind]
        exact hA.ne hij
      simpa only [pairTriple, Finset.image_insert, Finset.image_singleton, hroot, hdata] using
        P.baseline_pair_edge baseline hbase hne
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa only [pairTriple, Finset.image_insert, Finset.image_singleton, hroot, hdata] using hsel
      · simpa only [pairTriple, Finset.image_insert, Finset.image_singleton, hroot, hdata] using hshared

end TuranUniversality.StructuralThree.OrdinaryPhaseTests

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CylinderPhysicalModel CylinderPhysicalTyping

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
  (extraKind : Extra → StructuralPhysicalTypes.Kind State terminal)

/-- The real J/F/G matching incidence at the payload, also after adding
arbitrarily many isolated reservoir vertices. -/
theorem payload_phase_incidence (e : Fin 7) (he : e = 4 ∨ e = 5 ∨ e = 6) :
    (corePayload,corePhasePort (phasePermutation phase e 0)) ∈
      ((SaturatedReservoirExtension.presentation (L.presentation S hmodules phase inner) extraKind).relation e).incidence := by
  apply (SaturatedReservoirExtension.incidence_iff (L.presentation S hmodules phase inner) extraKind e _ _).mpr
  refine ⟨payload,phasePort (phasePermutation phase e 0),rfl,rfl,?_⟩
  rw [L.presentation_incidence]
  rcases he with rfl | rfl | rfl <;> cases phase <;>
    simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte]
  all_goals
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_univ _,?_⟩
    simp [phaseSource,phasePermutation]

end TuranUniversality.StructuralThree.CylinderReservoirLegality
