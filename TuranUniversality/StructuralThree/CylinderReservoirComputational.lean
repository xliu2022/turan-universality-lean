module

public import TuranUniversality.StructuralThree.CylinderReservoirIncidence
public import TuranUniversality.StructuralThree.CylinderComputationalLegality

@[expose] public section

/-! # Computational grammar survives actual isolated reservoir extension -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CompletedPhysicalRelations CylinderPhysicalModel CylinderPhysicalTyping
open DecodedGuardedPatterns DecodedMatchingRules DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics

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
local notation "schema" => StructuralPhysicalTypes.schema terminal initial

include hq

theorem computational_laws : Laws E S.rootBlock G schema := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i f hfit _ h01 h02
    have h0 := hfit 0
    have h1 := hfit 1
    have h2 := hfit 2
    fin_cases i
    · exact left_unique coreMaster_injective
        (jc_of_relation L S hmodules phase inner extraKind hq h0 h1 h01)
        (jc_of_relation L S hmodules phase inner extraKind hq h0 h2 h02)
    · exact right_unique coreHorizontal_injective
        (jc_of_relation L S hmodules phase inner extraKind hq h1 h0 (relation_symm _ _ _ h01))
        (jc_of_relation L S hmodules phase inner extraKind hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique coreHorizontal_injective
        (rc_of_relation L S hmodules phase inner extraKind hq h0 h1 h01)
        (rc_of_relation L S hmodules phase inner extraKind hq h0 h2 h02)
    · exact right_unique (coreMaster_injective.comp next_injective)
        (rc_of_relation L S hmodules phase inner extraKind hq h1 h0 (relation_symm _ _ _ h01))
        (rc_of_relation L S hmodules phase inner extraKind hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (coreMaster_injective.comp before_injective)
        (kc_of_relation L S hmodules phase inner extraKind hq h0 h1 h01)
        (kc_of_relation L S hmodules phase inner extraKind hq h0 h2 h02)
    · exact right_unique coreOutput_injective
        (kc_of_relation L S hmodules phase inner extraKind hq h1 h0 (relation_symm _ _ _ h01))
        (kc_of_relation L S hmodules phase inner extraKind hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (coreMaster_injective.comp after_injective)
        (timeH_of_relation L S hmodules phase inner extraKind hq h0 h1 h01)
        (timeH_of_relation L S hmodules phase inner extraKind hq h0 h2 h02)
    · exact right_unique (coreHorizontal_injective.comp before_injective)
        (timeH_of_relation L S hmodules phase inner extraKind hq h1 h0 (relation_symm _ _ _ h01))
        (timeH_of_relation L S hmodules phase inner extraKind hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (coreMaster_injective.comp after_injective)
        (timeB_of_relation L S hmodules phase inner extraKind hq h0 h1 h01)
        (timeB_of_relation L S hmodules phase inner extraKind hq h0 h2 h02)
    · exact right_unique coreOutput_injective
        (timeB_of_relation L S hmodules phase inner extraKind hq h1 h0 (relation_symm _ _ _ h01))
        (timeB_of_relation L S hmodules phase inner extraKind hq h2 h0 (relation_symm _ _ _ h02))
  · intro ks hks f hd hr
    have hk := (mem_assignments _ _).mp hks
    obtain ⟨c, hc0, hc1⟩ := jc_of_relation L S hmodules phase inner extraKind hq
      ⟨ks 0,hk 0,hd 0⟩ ⟨ks 1,hk 1,hd 1⟩ hr
    have h0 := kind_eq_of_declared L S hmodules phase inner extraKind hq (hd 0)
    have h1 := kind_eq_of_declared L S hmodules phase inner extraKind hq (hd 1)
    rw [← h0, ← h1, hc0, hc1]
    simp [kind, coreMaster, coreHorizontal, Labeling.kind, master, horizontal, StructuralPhysicalTypes.schema, StructuralPhysicalTypes.jCopies]
  · intro ks hks f hd hr
    have hk := (mem_assignments _ _).mp hks
    obtain ⟨c, hc0, hc1⟩ := kc_of_relation L S hmodules phase inner extraKind hq
      ⟨ks 0,hk 0,hd 0⟩ ⟨ks 1,hk 1,hd 1⟩ hr
    have h0 := kind_eq_of_declared L S hmodules phase inner extraKind hq (hd 0)
    have h1 := kind_eq_of_declared L S hmodules phase inner extraKind hq (hd 1)
    rw [← h0, ← h1, hc0, hc1]
    simp [kind, coreMaster, coreOutput, Labeling.kind, master, output, StructuralPhysicalTypes.schema, StructuralPhysicalTypes.kCopies]
  · intro f hf _ hj hk ht hu
    obtain ⟨cj,hj0,hj1⟩ := jc_of_relation L S hmodules phase inner extraKind hq
      (declared_mono (StructuralPhysicalTypes.nonterminalMasters_subset terminal) (hf 0))
      (declared_mono (StructuralPhysicalTypes.timeHorizontals_subset terminal) (hf 1)) hj
    obtain ⟨ck,hk0,hk2⟩ := kc_of_relation L S hmodules phase inner extraKind hq (hf 0) (hf 2) hk
    obtain ⟨ct,ht3,ht1⟩ := timeH_of_relation L S hmodules phase inner extraKind hq (hf 3) (hf 1) ht
    obtain ⟨cu,hu4,hu2⟩ := timeB_of_relation L S hmodules phase inner extraKind hq (hf 4) (hf 2) hu
    have hkj := coreMaster_injective (hj0.symm.trans hk0)
    have htj := coreHorizontal_injective (hj1.symm.trans ht1)
    have hkt := before_injective (hkj.symm.trans htj)
    have hku := coreOutput_injective (hk2.symm.trans hu2)
    rw [ht3,hu4,← hkt,← hku]
  · intro f hf _ hj hk ht hu
    obtain ⟨cj,hj0,hj2⟩ := jc_of_relation L S hmodules phase inner extraKind hq (hf 0)
      (declared_mono (StructuralPhysicalTypes.timeHorizontals_subset terminal) (hf 2)) hj
    obtain ⟨ck,hk1,hk3⟩ := kc_of_relation L S hmodules phase inner extraKind hq (hf 1) (hf 3) hk
    obtain ⟨ct,ht4,ht2⟩ := timeH_of_relation L S hmodules phase inner extraKind hq (hf 4) (hf 2) ht
    obtain ⟨cu,hu4,hu3⟩ := timeB_of_relation L S hmodules phase inner extraKind hq (hf 4) (hf 3) hu
    have htu := after_injective (coreMaster_injective (ht4.symm.trans hu4))
    have hjt := coreHorizontal_injective (hj2.symm.trans ht2)
    have hku := coreOutput_injective (hk3.symm.trans hu3)
    rw [hj0,hk1,hjt,htu,hku]
  · intro f hf ht hu hbad
    obtain ⟨ct,ht0,ht1⟩ := timeH_of_relation L S hmodules phase inner extraKind hq (hf 0) (hf 1) ht
    obtain ⟨cu,hu0,hu2⟩ := timeB_of_relation L S hmodules phase inner extraKind hq (hf 0) (hf 2) hu
    have htu := after_injective (coreMaster_injective (ht0.symm.trans hu0))
    rw [ht1,hu2,htu] at hbad
    exact time_same_leaves L S hmodules phase inner extraKind cu hbad

theorem computational_free (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) :
    Free E S.rootBlock (ComputationalGrammar.catalogue schema) G J :=
  (free_catalogue_iff E S.rootBlock G J schema).mpr (computational_laws L S hmodules phase inner extraKind hq)

theorem permissions_free (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.permissions terminal initial seedFlag) G J := by
  apply (ElementaryTypeRules.free_iff (StructuralLocalGrammar.Allowed terminal initial seedFlag)
    E S.rootBlock G J).mpr
  intro b s t a c ha hc hr
  by_cases hst : s = t
  · have hs := kind_eq_of_declared L S hmodules phase inner extraKind hq ha
    have ht := kind_eq_of_declared L S hmodules phase inner extraKind hq hc
    obtain ⟨e,rfl,he⟩ := (SaturatedReservoirExtension.presentation (L.presentation S hmodules phase inner) extraKind).relation_same_kind_domain b
      (hs.trans (hst.trans ht.symm)) hr
    apply Or.inr
    rw [hmodules e] at he
    exact ⟨hs ▸ he, ht ▸ (hs.trans (hst.trans ht.symm) ▸ he)⟩
  · exact Or.inl hst

end TuranUniversality.StructuralThree.CylinderReservoirLegality
