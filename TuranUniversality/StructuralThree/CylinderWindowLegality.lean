module

public import TuranUniversality.StructuralThree.CylinderCausalLegality
public import TuranUniversality.StructuralThree.StructuralWindowCompiler

@[expose] public section

/-! # Every actual physical window reads its cylinder coordinates

This converse to window extraction proves avoidance from the literal grid
labels.  The coordinates are recovered from the actual module incidences;
they are not an extra consistency certificate supplied to a pattern map.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open DecodedGuardedPatterns DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics
open CausalWindowGrammar CausalWindowSemantics

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)

/-- The table on the literal cylinder, before encoding physical vertices. -/
def GridTableLaw {n h v : ℕ} (D : Window n h v)
    (allowed : Finset (Fin n → StructuralPhysicalTypes.Kind State terminal)) : Prop :=
  ∀ c : Fin n → Cell H W,
    (∀ j, c (D.hTarget j) = next (c (D.hSource j))) →
    (∀ j, ∃ e : Event H W, c (D.vSource j) = before e ∧ c (D.vTarget j) = after e) →
    (fun i => StructuralPhysicalTypes.master terminal (L.state (c i))) ∈ allowed

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3) (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph (presentation L S hmodules phase inner)
local notation "E" => codePairs S.codes
local notation "schema" => StructuralPhysicalTypes.schema terminal initial

include hq

theorem master_of_declared {a : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) a) :
    ∃ c : Cell H W, a = master c := by
  classical
  have hm := (L.declaredIn_iff S hmodules phase inner hq _ a).mp ha
  have ha' : a ∈ verticesOfTypes (typePartition L.kind)
      (StructuralPhysicalTypes.masters terminal) := by
    simpa [verticesOfTypes, typePartition] using hm
  rw [L.master_domain] at ha'
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp ha'
  exact ⟨c, hc.symm⟩

/-- A typed present diagram in the constructed graph is a literal window
in the finite cylinder, even when its logical positions coincide. -/
theorem table_law_of_grid {n h v : ℕ} (D : Window n h v)
    (allowed : Finset (Fin n → StructuralPhysicalTypes.Kind State terminal))
    (hlaw : L.GridTableLaw D allowed) : TableLaw E S.rootBlock G schema D allowed := by
  classical
  intro ks hks f hd _ hedges
  have hm := (mem_assignments _ _).mp hks
  have hcrole (i : Fin n) : ks (cell i) ∈ cellRoles schema D i := by
    simpa only [roles, assignment_cell] using hm (cell i)
  have hmaster (i : Fin n) : DeclaredIn E G (StructuralPhysicalTypes.masters terminal)
      (f (cell i)) := ⟨_, (Finset.mem_filter.mp (hcrole i)).1, hd (cell i)⟩
  choose c hc using fun i => L.master_of_declared S hmodules phase inner hq (hmaster i)
  have hh (j : Fin h) : c (D.hTarget j) = next (c (D.hSource j)) := by
    have hp : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) (f (hPort j)) := by
      refine ⟨_, ?_, hd (hPort j)⟩
      simpa only [roles, assignment_hPort, StructuralPhysicalTypes.schema] using hm (hPort j)
    obtain ⟨d, hs, ht⟩ := L.horizontal_chain S hmodules phase inner hq
      (hmaster (D.hSource j)) hp (hmaster (D.hTarget j))
      (hedges ((some 0), (cell (D.hSource j), hPort j))
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [hEdges, StructuralPhysicalTypes.schema]⟩)))
      (hedges ((some 1), (hPort j, cell (D.hTarget j)))
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [hEdges, StructuralPhysicalTypes.schema]⟩)))
    have hs' := master_injective ((hc (D.hSource j)).symm.trans hs)
    exact master_injective ((hc (D.hTarget j)).symm.trans ht) |>.trans (congrArg next hs'.symm)
  have hv (j : Fin v) : ∃ e : Event H W,
      c (D.vSource j) = before e ∧ c (D.vTarget j) = after e := by
    have hs : DeclaredIn E G (StructuralPhysicalTypes.nonterminalMasters terminal)
        (f (cell (D.vSource j))) :=
      ⟨_, (Finset.mem_filter.mp (hcrole (D.vSource j))).2.1 j rfl, hd (cell (D.vSource j))⟩
    have ht : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial)
        (f (cell (D.vTarget j))) :=
      ⟨_, (Finset.mem_filter.mp (hcrole (D.vTarget j))).2.2 j rfl, hd (cell (D.vTarget j))⟩
    have hp : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) (f (vBPort j)) := by
      refine ⟨_, ?_, hd (vBPort j)⟩
      simpa only [roles, assignment_vBPort, StructuralPhysicalTypes.schema] using hm (vBPort j)
    obtain ⟨e, hs', ht'⟩ := L.vertical_chain S hmodules phase inner hq hs hp ht
      (hedges ((some 2), (cell (D.vSource j), vBPort j))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [vEdges, StructuralPhysicalTypes.schema]⟩)))
      (hedges ((some 3), (cell (D.vTarget j), vBPort j))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [vEdges, StructuralPhysicalTypes.schema]⟩)))
    exact ⟨e, master_injective ((hc _).symm.trans hs'), master_injective ((hc _).symm.trans ht')⟩
  have heq : (fun i => ks (cell i)) =
      (fun i => StructuralPhysicalTypes.master terminal (L.state (c i))) := by
    funext i
    have hk := L.kind_eq_of_declared S hmodules phase inner hq (hd (cell i))
    rw [hc i] at hk
    exact hk.symm
  rw [heq]
  exact hlaw c hh hv

theorem window_free_of_grid (J : RGraph (Roots ⊕ Vertex H W) 3) {n h v : ℕ}
    (D : Window n h v) (allowed : Finset (Fin n → StructuralPhysicalTypes.Kind State terminal))
    (hlaw : L.GridTableLaw D allowed) :
    Free E S.rootBlock (CausalWindowGrammar.family schema D allowed) G J :=
  (free_family_iff E S.rootBlock G J schema D allowed).mpr
    (L.table_law_of_grid S hmodules phase inner hq D allowed hlaw)

theorem tableFamily_free_of_grid (J : RGraph (Roots ⊕ Vertex H W) 3)
    (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
    (hlaw : ∀ R ∈ rules, L.GridTableLaw R.shape R.allowed) :
    Free E S.rootBlock (StructuralWindowCompiler.tableFamily terminal initial rules) G J := by
  induction rules with
  | nil => simp [StructuralWindowCompiler.tableFamily, Free]
  | cons R rules ih =>
    apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    exact ⟨L.window_free_of_grid S hmodules phase inner hq J R.shape R.allowed (hlaw R (by simp)),
      ih (fun T hT => hlaw T (by simp [hT]))⟩

theorem rules_free_of_grid (J : RGraph (Roots ⊕ Vertex H W) 3)
    (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
    (hlaw : ∀ R ∈ rules, L.GridTableLaw R.shape R.allowed) :
    Free E S.rootBlock (StructuralWindowCompiler.family terminal initial seedFlag rules) G J :=
  (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    ⟨L.causal_free S hmodules phase inner hq J,
      L.tableFamily_free_of_grid S hmodules phase inner hq J rules hlaw⟩

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
