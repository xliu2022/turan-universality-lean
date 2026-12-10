module

public import TuranUniversality.StructuralThree.CylinderComputationalLegality

@[expose] public section

/-! # Actual phase matching, opposition and single-anchor legality -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open DecodedGuardedPatterns DecodedMatchingRules DecodedMatchingCatalogue
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

def phasePermutation (phase : Bool) (e : Fin 7) : Fin 2 ≃ Fin 2 :=
  if e = 4 then Equiv.refl _ else if e = 5 then Equiv.addRight 1 else
    if phase then Equiv.addRight 1 else Equiv.refl _

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)

omit [Fintype State] [DecidableEq State] in
theorem kind_payload_iff (a : Vertex H W) :
    L.kind a = StructuralPhysicalTypes.payload terminal ↔ a = payload := by
  rcases a with c | c | c | i <;>
    simp [kind, payload, StructuralPhysicalTypes.master, StructuralPhysicalTypes.horizontal,
      StructuralPhysicalTypes.output, StructuralPhysicalTypes.payload]

theorem phase_opposition (i j : Fin 2) (hij : i = j + 1) :
    ¬ ((L.kind (phaseSource i) = StructuralPhysicalTypes.payload terminal ∧
         L.kind (phaseSource j) = StructuralPhysicalTypes.payload terminal) ∨
       (L.kind (phaseSource i) ∈ StructuralPhysicalTypes.seeds terminal initial seedFlag ∧
         L.kind (phaseSource j) ∈ StructuralPhysicalTypes.seeds terminal initial seedFlag)) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [phaseSource, kind, seed, master, payload, StructuralPhysicalTypes.payload,
      StructuralPhysicalTypes.master, StructuralPhysicalTypes.seeds]

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3) (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph (presentation L S hmodules phase inner)
local notation "E" => codePairs S.codes
local notation "X" => StructuralPhaseRules.leftTypes (StructuralPhysicalTypes.payload terminal)
  (StructuralPhysicalTypes.seeds terminal initial seedFlag)
local notation "Y" => ({StructuralPhysicalTypes.phase terminal} :
  Finset (StructuralPhysicalTypes.Kind State terminal))

include hq

theorem phase_of_relation (e : Fin 7) (he : e = 4 ∨ e = 5 ∨ e = 6) {a b : Vertex H W}
    (ha : DeclaredIn E G X a) (hb : DeclaredIn E G Y b)
    (hr : Relation S.rootBlock G (some e) a b) :
    ∃ i : Fin 2, a = phaseSource i ∧ b = phasePort (phasePermutation phase e i) := by
  classical
  have hp := L.cross_incidence S hmodules phase inner hq e
    (by rcases he with rfl | rfl | rfl <;>
        simpa [StructuralPhysicalTypes.modules, StructuralPhaseRules.leftTypes] using ha)
    (by rcases he with rfl | rfl | rfl <;>
        simpa [StructuralPhysicalTypes.modules] using hb) hr
  rcases he with rfl | rfl | rfl <;> cases phase <;>
    simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  all_goals
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    refine ⟨i, (congrArg Prod.fst hi).symm, ?_⟩
    simpa [phasePermutation] using (congrArg Prod.snd hi).symm

omit hq in
theorem catalogue_free_of_unique (J : RGraph (Roots ⊕ Vertex H W) 3)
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

theorem phase_matching_free (J : RGraph (Roots ⊕ Vertex H W) 3) (e : Fin 7)
    (he : e = 4 ∨ e = 5 ∨ e = 6) :
    Free E S.rootBlock (StructuralPhaseRules.matching (StructuralPhysicalTypes.payload terminal)
      (StructuralPhysicalTypes.seeds terminal initial seedFlag) (StructuralPhysicalTypes.phase terminal) (some e)) G J := by
  apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
  constructor
  · apply L.catalogue_free_of_unique S hmodules phase inner J X Y (some e)
    intro a c d ha hc hd hac had
    exact left_unique phaseSource_injective
      (L.phase_of_relation S hmodules phase inner hq e he ha hc hac)
      (L.phase_of_relation S hmodules phase inner hq e he ha hd had)
  · apply L.catalogue_free_of_unique S hmodules phase inner J Y X (some e)
    intro a c d ha hc hd hac had
    exact right_unique (phasePort_injective.comp (phasePermutation phase e).injective)
      (L.phase_of_relation S hmodules phase inner hq e he hc ha (relation_symm _ _ _ hac))
      (L.phase_of_relation S hmodules phase inner hq e he hd ha (relation_symm _ _ _ had))

theorem phase_free (J : RGraph (Roots ⊕ Vertex H W) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.phaseRules terminal initial seedFlag) G J := by
  unfold StructuralLocalGrammar.phaseRules StructuralPhaseRules.family
  simp only [DecodedPatternFamilies.free_union]
  refine ⟨⟨⟨⟨L.phase_matching_free S hmodules phase inner hq J 4 (by simp),
    L.phase_matching_free S hmodules phase inner hq J 5 (by simp)⟩,
    L.phase_matching_free S hmodules phase inner hq J 6 (by simp)⟩, ?_⟩, ?_⟩
  · apply (StructuralPhaseRules.free_opposition_iff E S.rootBlock G J
      (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.seeds terminal initial seedFlag)
      (StructuralPhysicalTypes.phase terminal) (some 4) (some 5)).mpr
    intro s t hst a b c _ ha hb hc hr
    have hs : s ∈ X := by rcases hst with ⟨rfl,_⟩ | ⟨hs,_⟩ <;> simp [StructuralPhaseRules.leftTypes, *]
    have ht : t ∈ X := by rcases hst with ⟨_,rfl⟩ | ⟨_,ht⟩ <;> simp [StructuralPhaseRules.leftTypes, *]
    obtain ⟨i,hi,hbi⟩ := L.phase_of_relation S hmodules phase inner hq 4 (by simp)
      ⟨s,hs,ha⟩ ⟨_,by simp,hb⟩ hr.1
    obtain ⟨j,hj,hbj⟩ := L.phase_of_relation S hmodules phase inner hq 5 (by simp)
      ⟨t,ht,hc⟩ ⟨_,by simp,hb⟩ hr.2
    have hij : i = j + 1 := by
      have hh := phasePort_injective (hbi.symm.trans hbj)
      simpa [phasePermutation] using hh
    have hsa := L.kind_eq_of_declared S hmodules phase inner hq ha
    have htc := L.kind_eq_of_declared S hmodules phase inner hq hc
    rw [← hsa, ← htc, hi, hj] at hst
    exact L.phase_opposition i j hij hst
  · intro Q hQ
    have hQ' := Finset.mem_singleton.mp hQ
    subst Q
    rintro ⟨f,hguard,hat⟩
    obtain ⟨h0,_,h2,_,_,_⟩ :=
      (DecodedMatchingRules.singleAnchor_atoms_iff E S.rootBlock G J
        (StructuralPhysicalTypes.payload terminal) (StructuralPhysicalTypes.phase terminal) (some 4) f).mp hat
    have hf0 := (L.kind_payload_iff (f 0)).mp (L.kind_eq_of_declared S hmodules phase inner hq h0)
    have hf2 := (L.kind_payload_iff (f 2)).mp (L.kind_eq_of_declared S hmodules phase inner hq h2)
    exact (by decide : (0 : Fin 4) ≠ 2) (hguard.injective G f (hf0.trans hf2.symm))

theorem local_free (J : RGraph (Roots ⊕ Vertex H W) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.family terminal initial seedFlag) G J := by
  apply (StructuralLocalGrammar.free_iff terminal initial seedFlag E S.rootBlock G J).mpr
  exact ⟨L.computational_free S hmodules phase inner hq J,
    L.phase_free S hmodules phase inner hq J, L.permissions_free S hmodules phase inner hq J⟩

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
