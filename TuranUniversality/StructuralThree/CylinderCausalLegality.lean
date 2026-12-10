module

public import TuranUniversality.StructuralThree.CylinderPhaseLegality
public import TuranUniversality.StructuralThree.StructuralCausalRules

@[expose] public section

/-! # Actual commuting squares and horizontal boundary flags in the core -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open DecodedGuardedPatterns DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics
open CausalCommutationGrammar CausalCommutationSemantics

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

theorem after_commutes_next {a b : Event H W} (h : before b = next (before a)) :
    after b = next (after a) := by
  apply Prod.ext
  · apply Fin.ext
    simpa only [before, after, next, Fin.val_succ, Fin.val_castSucc] using
      congrArg (fun c : Cell H W => c.1.val + 1) h
  · simpa only [before, after, next] using congrArg (fun c : Cell H W => c.2) h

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

theorem horizontal_chain {a p b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) a)
    (hp : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) p)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) b)
    (hj : Relation S.rootBlock G (some 0) a p) (hr : Relation S.rootBlock G (some 1) p b) :
    ∃ c : Cell H W, a = master c ∧ b = master (next c) := by
  obtain ⟨c,ha',hp'⟩ := L.jc_of_relation S hmodules phase inner hq ha hp hj
  obtain ⟨d,hp'',hb'⟩ := L.rc_of_relation S hmodules phase inner hq hp hb hr
  have hcd := horizontal_injective (hp'.symm.trans hp'')
  exact ⟨c,ha',by simpa only [← hcd] using hb'⟩

/-- The output-copy and its actual time incidence already identify the
vertical endpoints; the other completed leaves cannot change them. -/
theorem vertical_chain {a p b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.nonterminalMasters terminal) a)
    (hp : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) p)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) b)
    (hk : Relation S.rootBlock G (some 2) a p) (ht : Relation S.rootBlock G (some 3) b p) :
    ∃ c : Event H W, a = master (before c) ∧ b = master (after c) := by
  obtain ⟨c,ha,hp'⟩ := L.kc_of_relation S hmodules phase inner hq ha hp hk
  obtain ⟨d,hb,hp''⟩ := L.timeB_of_relation S hmodules phase inner hq hb hp ht
  have hcd := output_injective (hp'.symm.trans hp'')
  exact ⟨c,ha,by simpa only [← hcd] using hb⟩

theorem square_law : SquareLaw E S.rootBlock G schema := by
  intro f hf _ he
  have h0m := declared_mono Finset.inter_subset_left (hf 0)
  have h0k := declared_mono Finset.inter_subset_right (hf 0)
  have h1m := declared_mono Finset.inter_subset_left (hf 1)
  have h1k := declared_mono Finset.inter_subset_right (hf 1)
  have h2m := declared_mono Finset.inter_subset_left (hf 2)
  have h2t := declared_mono Finset.inter_subset_right (hf 2)
  obtain ⟨c,hc0,hc1⟩ := L.horizontal_chain S hmodules phase inner hq h0m (hf 5) h1m
    (he ((some 0),(0,5)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
    (he ((some 1),(5,1)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
  obtain ⟨a,ha0,ha2⟩ := L.vertical_chain S hmodules phase inner hq h0k (hf 7) h2t
    (he ((some 2),(0,7)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
    (he ((some 3),(2,7)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
  obtain ⟨d,hd2,hd3⟩ := L.horizontal_chain S hmodules phase inner hq h2m (hf 8) (hf 3)
    (he ((some 0),(2,8)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
    (he ((some 1),(8,3)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
  obtain ⟨b,hb1,hb4⟩ := L.vertical_chain S hmodules phase inner hq h1k (hf 10) (hf 4)
    (he ((some 2),(1,10)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
    (he ((some 3),(4,10)) (by simp [squareEdges, StructuralPhysicalTypes.schema]))
  have hca := master_injective (hc0.symm.trans ha0)
  have hda := master_injective (hd2.symm.trans ha2)
  have hbc : before b = next (before a) := by
    have h := master_injective (hb1.symm.trans hc1)
    simpa only [hca] using h
  rw [hd3,hb4,hda,after_commutes_next hbc]

omit [Fintype State] [DecidableEq State] [Fintype Roots] [DecidableEq Roots] hq in
theorem horizontal_flags (c : Cell H W) :
    terminal (L.state c) = terminal (L.state (next c)) ∧
      initial (L.state c) = initial (L.state (next c)) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [L.terminal_iff, L.terminal_iff]
    rfl
  · apply Bool.eq_iff_iff.mpr
    rw [L.initial_iff, L.initial_iff]
    rfl

theorem horizontal_flag_law : HorizontalLaw E S.rootBlock G schema
    (StructuralCausalRules.allowedHorizontal terminal initial) := by
  intro ks hks f hd _ hj hr
  have hk := (mem_assignments _ _).mp hks
  obtain ⟨c,h0,h2⟩ := L.horizontal_chain S hmodules phase inner hq
    ⟨ks 0,hk 0,hd 0⟩ ⟨ks 1,hk 1,hd 1⟩ ⟨ks 2,hk 2,hd 2⟩ hj hr
  have h0' := L.kind_eq_of_declared S hmodules phase inner hq (hd 0)
  have h2' := L.kind_eq_of_declared S hmodules phase inner hq (hd 2)
  rw [← h0',← h2',h0,h2]
  exact (StructuralCausalRules.mem_allowedHorizontal terminal initial _ _).mpr (L.horizontal_flags c)

theorem causal_free (J : RGraph (Roots ⊕ Vertex H W) 3) :
    Free E S.rootBlock (StructuralCausalRules.family terminal initial seedFlag) G J := by
  apply (StructuralCausalRules.free_iff terminal initial seedFlag E S.rootBlock G J).mpr
  exact ⟨L.local_free S hmodules phase inner hq J,
    L.square_law S hmodules phase inner hq, L.horizontal_flag_law S hmodules phase inner hq⟩

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
