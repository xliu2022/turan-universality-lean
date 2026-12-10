module

public import TuranUniversality.StructuralThree.CylinderIncidenceSemantics
public import TuranUniversality.StructuralThree.StructuralLocalGrammar

@[expose] public section

/-! # Actual computational capacity, copying and coherence of the cylinder -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open DecodedGuardedPatterns DecodedMatchingRules DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

theorem left_unique {I V : Type*} {f g : I → V} (hf : Function.Injective f) {a b c : V}
    (hab : ∃ i, a = f i ∧ b = g i) (hac : ∃ i, a = f i ∧ c = g i) : b = c := by
  obtain ⟨i, ha, rfl⟩ := hab
  obtain ⟨j, hb, rfl⟩ := hac
  exact congrArg g (hf (ha.symm.trans hb))

theorem right_unique {I V : Type*} {f g : I → V} (hg : Function.Injective g) {a b c : V}
    (hab : ∃ i, b = f i ∧ a = g i) (hac : ∃ i, c = f i ∧ a = g i) : b = c := by
  obtain ⟨i, rfl, ha⟩ := hab
  obtain ⟨j, rfl, hb⟩ := hac
  exact congrArg f (hg (ha.symm.trans hb))

theorem declared_mono {Roots Data K : Type*} [DecidableEq Roots] [DecidableEq Data]
    [Fintype K] [DecidableEq K] {E : K → Finset (Finset Roots)} {G : RGraph (Roots ⊕ Data) 3}
    {X Y : Finset K} (h : X ⊆ Y) {a : Data} (ha : DeclaredIn E G X a) : DeclaredIn E G Y a := by
  obtain ⟨k,hk,hd⟩ := ha
  exact ⟨k,h hk,hd⟩

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)
variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3) (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph (presentation L S hmodules phase inner)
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
    · exact left_unique master_injective
        (L.jc_of_relation S hmodules phase inner hq h0 h1 h01)
        (L.jc_of_relation S hmodules phase inner hq h0 h2 h02)
    · exact right_unique horizontal_injective
        (L.jc_of_relation S hmodules phase inner hq h1 h0 (relation_symm _ _ _ h01))
        (L.jc_of_relation S hmodules phase inner hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique horizontal_injective
        (L.rc_of_relation S hmodules phase inner hq h0 h1 h01)
        (L.rc_of_relation S hmodules phase inner hq h0 h2 h02)
    · exact right_unique (master_injective.comp next_injective)
        (L.rc_of_relation S hmodules phase inner hq h1 h0 (relation_symm _ _ _ h01))
        (L.rc_of_relation S hmodules phase inner hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (master_injective.comp before_injective)
        (L.kc_of_relation S hmodules phase inner hq h0 h1 h01)
        (L.kc_of_relation S hmodules phase inner hq h0 h2 h02)
    · exact right_unique output_injective
        (L.kc_of_relation S hmodules phase inner hq h1 h0 (relation_symm _ _ _ h01))
        (L.kc_of_relation S hmodules phase inner hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (master_injective.comp after_injective)
        (L.timeH_of_relation S hmodules phase inner hq h0 h1 h01)
        (L.timeH_of_relation S hmodules phase inner hq h0 h2 h02)
    · exact right_unique (horizontal_injective.comp before_injective)
        (L.timeH_of_relation S hmodules phase inner hq h1 h0 (relation_symm _ _ _ h01))
        (L.timeH_of_relation S hmodules phase inner hq h2 h0 (relation_symm _ _ _ h02))
    · exact left_unique (master_injective.comp after_injective)
        (L.timeB_of_relation S hmodules phase inner hq h0 h1 h01)
        (L.timeB_of_relation S hmodules phase inner hq h0 h2 h02)
    · exact right_unique output_injective
        (L.timeB_of_relation S hmodules phase inner hq h1 h0 (relation_symm _ _ _ h01))
        (L.timeB_of_relation S hmodules phase inner hq h2 h0 (relation_symm _ _ _ h02))
  · intro ks hks f hd hr
    have hk := (mem_assignments _ _).mp hks
    obtain ⟨c, hc0, hc1⟩ := L.jc_of_relation S hmodules phase inner hq
      ⟨ks 0,hk 0,hd 0⟩ ⟨ks 1,hk 1,hd 1⟩ hr
    have h0 := L.kind_eq_of_declared S hmodules phase inner hq (hd 0)
    have h1 := L.kind_eq_of_declared S hmodules phase inner hq (hd 1)
    rw [← h0, ← h1, hc0, hc1]
    simp [kind, master, horizontal, StructuralPhysicalTypes.schema, StructuralPhysicalTypes.jCopies]
  · intro ks hks f hd hr
    have hk := (mem_assignments _ _).mp hks
    obtain ⟨c, hc0, hc1⟩ := L.kc_of_relation S hmodules phase inner hq
      ⟨ks 0,hk 0,hd 0⟩ ⟨ks 1,hk 1,hd 1⟩ hr
    have h0 := L.kind_eq_of_declared S hmodules phase inner hq (hd 0)
    have h1 := L.kind_eq_of_declared S hmodules phase inner hq (hd 1)
    rw [← h0, ← h1, hc0, hc1]
    simp [kind, master, output, StructuralPhysicalTypes.schema, StructuralPhysicalTypes.kCopies]
  · intro f hf _ hj hk ht hu
    obtain ⟨cj,hj0,hj1⟩ := L.jc_of_relation S hmodules phase inner hq
      (declared_mono (StructuralPhysicalTypes.nonterminalMasters_subset terminal) (hf 0))
      (declared_mono (StructuralPhysicalTypes.timeHorizontals_subset terminal) (hf 1)) hj
    obtain ⟨ck,hk0,hk2⟩ := L.kc_of_relation S hmodules phase inner hq (hf 0) (hf 2) hk
    obtain ⟨ct,ht3,ht1⟩ := L.timeH_of_relation S hmodules phase inner hq (hf 3) (hf 1) ht
    obtain ⟨cu,hu4,hu2⟩ := L.timeB_of_relation S hmodules phase inner hq (hf 4) (hf 2) hu
    have hkj := master_injective (hj0.symm.trans hk0)
    have htj := horizontal_injective (hj1.symm.trans ht1)
    have hkt := before_injective (hkj.symm.trans htj)
    have hku := output_injective (hk2.symm.trans hu2)
    rw [ht3,hu4,← hkt,← hku]
  · intro f hf _ hj hk ht hu
    obtain ⟨cj,hj0,hj2⟩ := L.jc_of_relation S hmodules phase inner hq (hf 0)
      (declared_mono (StructuralPhysicalTypes.timeHorizontals_subset terminal) (hf 2)) hj
    obtain ⟨ck,hk1,hk3⟩ := L.kc_of_relation S hmodules phase inner hq (hf 1) (hf 3) hk
    obtain ⟨ct,ht4,ht2⟩ := L.timeH_of_relation S hmodules phase inner hq (hf 4) (hf 2) ht
    obtain ⟨cu,hu4,hu3⟩ := L.timeB_of_relation S hmodules phase inner hq (hf 4) (hf 3) hu
    have htu := after_injective (master_injective (ht4.symm.trans hu4))
    have hjt := horizontal_injective (hj2.symm.trans ht2)
    have hku := output_injective (hk3.symm.trans hu3)
    rw [hj0,hk1,hjt,htu,hku]
  · intro f hf ht hu hbad
    obtain ⟨ct,ht0,ht1⟩ := L.timeH_of_relation S hmodules phase inner hq (hf 0) (hf 1) ht
    obtain ⟨cu,hu0,hu2⟩ := L.timeB_of_relation S hmodules phase inner hq (hf 0) (hf 2) hu
    have htu := after_injective (master_injective (ht0.symm.trans hu0))
    rw [ht1,hu2,htu] at hbad
    exact L.time_same_leaves S hmodules phase inner cu hbad

theorem computational_free (J : RGraph (Roots ⊕ Vertex H W) 3) :
    Free E S.rootBlock (ComputationalGrammar.catalogue schema) G J :=
  (free_catalogue_iff E S.rootBlock G J schema).mpr (L.computational_laws S hmodules phase inner hq)

theorem permissions_free (J : RGraph (Roots ⊕ Vertex H W) 3) :
    Free E S.rootBlock (StructuralLocalGrammar.permissions terminal initial seedFlag) G J := by
  apply (ElementaryTypeRules.free_iff (StructuralLocalGrammar.Allowed terminal initial seedFlag)
    E S.rootBlock G J).mpr
  intro b s t a c ha hc hr
  by_cases hst : s = t
  · have hs := L.kind_eq_of_declared S hmodules phase inner hq ha
    have ht := L.kind_eq_of_declared S hmodules phase inner hq hc
    obtain ⟨e,rfl,he⟩ := (L.presentation S hmodules phase inner).relation_same_kind_domain b
      (hs.trans (hst.trans ht.symm)) hr
    apply Or.inr
    rw [hmodules e] at he
    exact ⟨hs ▸ he, ht ▸ (hs.trans (hst.trans ht.symm) ▸ he)⟩
  · exact Or.inl hst

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
