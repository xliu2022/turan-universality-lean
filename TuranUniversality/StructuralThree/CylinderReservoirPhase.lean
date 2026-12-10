module

public import TuranUniversality.StructuralThree.CylinderReservoirComputational

@[expose] public section

/-! # Phase matching and single anchors persist with isolated reservoirs -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CompletedPhysicalRelations CylinderPhysicalModel CylinderPhysicalTyping
open DecodedGuardedPatterns DecodedMatchingRules DecodedMatchingCatalogue

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
variable {Extra : Type w} [Fintype Extra] [DecidableEq Extra]
variable (L : Labeling terminal initial seedFlag H W)
variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3)
variable (extraKind : Extra → StructuralPhysicalTypes.Kind State terminal)
variable (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph
  (SaturatedReservoirExtension.presentation (Labeling.presentation L S hmodules phase inner) extraKind)
local notation "E" => codePairs S.codes
local notation "X" => StructuralPhaseRules.leftTypes (StructuralPhysicalTypes.payload terminal)
  (StructuralPhysicalTypes.seeds terminal initial seedFlag)
local notation "Y" => ({StructuralPhysicalTypes.phase terminal} :
  Finset (StructuralPhysicalTypes.Kind State terminal))

include hq

theorem phase_of_relation (e : Fin 7) (he : e = 4 ∨ e = 5 ∨ e = 6) {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G X a) (hb : DeclaredIn E G Y b)
    (hr : Relation S.rootBlock G (some e) a b) :
    ∃ i : Fin 2, a = corePhaseSource i ∧ b = corePhasePort (phasePermutation phase e i) := by
  classical
  have hp := cross_incidence L S hmodules phase inner extraKind hq e
    (by rcases he with rfl | rfl | rfl <;>
        simpa [StructuralPhysicalTypes.modules, StructuralPhaseRules.leftTypes] using ha)
    (by rcases he with rfl | rfl | rfl <;>
        simpa [StructuralPhysicalTypes.modules] using hb) hr
  obtain ⟨x,y,hax,hby,hp⟩ := hp
  rcases he with rfl | rfl | rfl <;> cases phase <;>
    simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  all_goals
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    refine ⟨i, hax.trans (congrArg Sum.inl (congrArg Prod.fst hi).symm), ?_⟩
    simpa [phasePermutation, corePhasePort] using
      hby.trans (congrArg Sum.inl (congrArg Prod.snd hi).symm)

omit hq in
theorem catalogue_free_of_unique (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3)
    (A B : Finset (StructuralPhysicalTypes.Kind State terminal)) (b : StructuralPhysicalTypes.Block)
    (hu : ∀ a c d, DeclaredIn E G A a → DeclaredIn E G B c → DeclaredIn E G B d →
      Relation S.rootBlock G b a c → Relation S.rootBlock G b a d → c = d) :
    Free E S.rootBlock (DecodedMatchingCatalogue.catalogue A B b) G J := by
  intro Q hQ
  obtain ⟨s,hs,t,ht,u,hu',rfl⟩ := (DecodedMatchingCatalogue.mem_catalogue A B b Q).mp hQ
  rintro ⟨f,hguard,hat⟩
  obtain ⟨h0,h1,h2,h01,h02⟩ :=
    (DecodedMatchingCatalogue.fork_atoms_iff E S.rootBlock G J s t u b f).mp hat
  have he := hu (f 0) (f 1) (f 2) ⟨s,hs,h0⟩ ⟨t,ht,h1⟩ ⟨u,hu',h2⟩ h01 h02
  exact (by decide : (1 : Fin 3) ≠ 2) (hguard.injective G f he)

theorem phase_matching_free (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) (e : Fin 7)
    (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Free E S.rootBlock (StructuralPhaseRules.matching (StructuralPhysicalTypes.payload terminal)
      (StructuralPhysicalTypes.seeds terminal initial seedFlag) (StructuralPhysicalTypes.phase terminal) (some e)) G J := by
  apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
  constructor
  · apply catalogue_free_of_unique L S hmodules phase inner extraKind J X Y (some e)
    intro a c d ha hc hd hac had
    exact left_unique corePhaseSource_injective
      (phase_of_relation L S hmodules phase inner extraKind hq e he ha hc hac)
      (phase_of_relation L S hmodules phase inner extraKind hq e he ha hd had)
  · apply catalogue_free_of_unique L S hmodules phase inner extraKind J Y X (some e)
    intro a c d ha hc hd hac had
    exact right_unique (corePhasePort_injective.comp (phasePermutation phase e).injective)
      (phase_of_relation L S hmodules phase inner extraKind hq e he hc ha (relation_symm _ _ _ hac))
      (phase_of_relation L S hmodules phase inner extraKind hq e he hd ha (relation_symm _ _ _ had))

theorem phase_free (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.phaseRules terminal initial seedFlag) G J := by
  unfold StructuralLocalGrammar.phaseRules StructuralPhaseRules.family
  simp only [DecodedPatternFamilies.free_union]
  refine ⟨⟨⟨⟨phase_matching_free L S hmodules phase inner extraKind hq J 4 (by simp),
    phase_matching_free L S hmodules phase inner extraKind hq J 5 (by simp)⟩,
    phase_matching_free L S hmodules phase inner extraKind hq J 6 (by simp)⟩, ?_⟩, ?_⟩
  · apply (StructuralPhaseRules.free_opposition_iff E S.rootBlock G J
      (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.seeds terminal initial seedFlag)
      (StructuralPhysicalTypes.phase terminal) (some 4) (some 5)).mpr
    intro s t hst a b c _ ha hb hc hr
    have hs : s ∈ X := by rcases hst with ⟨rfl,_⟩ | ⟨hs,_⟩ <;> simp [StructuralPhaseRules.leftTypes, *]
    have ht : t ∈ X := by rcases hst with ⟨_,rfl⟩ | ⟨_,ht⟩ <;> simp [StructuralPhaseRules.leftTypes, *]
    obtain ⟨i,hi,hbi⟩ := phase_of_relation L S hmodules phase inner extraKind hq 4 (by simp)
      ⟨s,hs,ha⟩ ⟨_,by simp,hb⟩ hr.1
    obtain ⟨j,hj,hbj⟩ := phase_of_relation L S hmodules phase inner extraKind hq 5 (by simp)
      ⟨t,ht,hc⟩ ⟨_,by simp,hb⟩ hr.2
    have hij : i = j + 1 := by
      have hh := corePhasePort_injective (hbi.symm.trans hbj)
      simpa [phasePermutation] using hh
    have hsa := kind_eq_of_declared L S hmodules phase inner extraKind hq ha
    have htc := kind_eq_of_declared L S hmodules phase inner extraKind hq hc
    rw [← hsa, ← htc, hi, hj] at hst
    exact L.phase_opposition i j hij hst
  · intro Q hQ
    have hQ' := Finset.mem_singleton.mp hQ
    subst Q
    rintro ⟨f,hguard,hat⟩
    obtain ⟨h0,h1,h2,h3,h01,h23⟩ :=
      (DecodedMatchingRules.singleAnchor_atoms_iff E S.rootBlock G J
        (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.phase terminal) (some 4) f).mp hat
    obtain ⟨i,hi,_⟩ := phase_of_relation L S hmodules phase inner extraKind hq 4 (by simp)
      ⟨_,by simp [StructuralPhaseRules.leftTypes],h0⟩ ⟨_,by simp,h1⟩ h01
    obtain ⟨j,hj,_⟩ := phase_of_relation L S hmodules phase inner extraKind hq 4 (by simp)
      ⟨_,by simp [StructuralPhaseRules.leftTypes],h2⟩ ⟨_,by simp,h3⟩ h23
    have hki := kind_eq_of_declared L S hmodules phase inner extraKind hq h0
    have hkj := kind_eq_of_declared L S hmodules phase inner extraKind hq h2
    rw [hi] at hki
    rw [hj] at hkj
    have hpi := (L.kind_payload_iff (phaseSource i)).mp hki
    have hpj := (L.kind_payload_iff (phaseSource j)).mp hkj
    have hf : f 0 = f 2 := hi.trans ((congrArg Sum.inl (hpi.trans hpj.symm)).trans hj.symm)
    exact (by decide : (0 : Fin 4) ≠ 2) (hguard.injective G f hf)

theorem local_free (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.family terminal initial seedFlag) G J := by
  apply (StructuralLocalGrammar.free_iff terminal initial seedFlag E S.rootBlock G J).mpr
  exact ⟨computational_free L S hmodules phase inner extraKind hq J,
    phase_free L S hmodules phase inner extraKind hq J, permissions_free L S hmodules phase inner extraKind hq J⟩

end TuranUniversality.StructuralThree.CylinderReservoirLegality
