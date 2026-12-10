module

public import TuranUniversality.StructuralThree.CylinderReservoirCausal
public import TuranUniversality.StructuralThree.CylinderWindowLegality

@[expose] public section

/-! # Present machine windows in the core with isolated reservoirs

Each logical cell of the actual interpreter windows touches an arrow.
Those arrows force it into the original cylinder, so its original literal
table check applies.  Arbitrary unused state types may occur in reservoirs.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CylinderPhysicalModel CylinderPhysicalTyping
open DecodedGuardedPatterns DecodedMatchingCatalogue ComputationalGrammar ComputationalSemantics
open CausalWindowGrammar CausalWindowSemantics

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

def EveryCellIncident {n h v : ℕ} (D : Window n h v) : Prop :=
  ∀ i, (∃ j, D.hSource j = i) ∨ (∃ j, D.hTarget j = i) ∨
    (∃ j, D.vSource j = i) ∨ (∃ j, D.vTarget j = i)

theorem prefix_incident (k : ℕ) (hk : 0 < k) : EveryCellIncident (prefixWindow k) := by
  intro i
  by_cases hi : i.val < k
  · exact Or.inl ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
  · apply Or.inr ∘ Or.inl
    refine ⟨⟨k-1,by omega⟩, Fin.ext ?_⟩
    change k - 1 + 1 = i.val
    have := i.isLt
    omega

theorem radiusOne_incident : EveryCellIncident radiusOne := by
  intro i
  fin_cases i
  · exact Or.inl ⟨0,rfl⟩
  · exact Or.inl ⟨1,rfl⟩
  · exact Or.inr (Or.inl ⟨1,rfl⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨0,rfl⟩))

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

theorem table_law_of_grid {n h v : ℕ} (D : Window n h v)
    (allowed : Finset (Fin n → StructuralPhysicalTypes.Kind State terminal))
    (hinc : EveryCellIncident D) (hlaw : L.GridTableLaw D allowed) :
    TableLaw E S.rootBlock G schema D allowed := by
  classical
  intro ks hks f hd _ hedges
  have hm := (mem_assignments _ _).mp hks
  have hcrole (i : Fin n) : ks (cell i) ∈ cellRoles schema D i := by
    simpa only [roles, assignment_cell] using hm (cell i)
  have hmaster (i : Fin n) : DeclaredIn E G (StructuralPhysicalTypes.masters terminal)
      (f (cell i)) := ⟨_, (Finset.mem_filter.mp (hcrole i)).1, hd (cell i)⟩
  have hhor (j : Fin h) : ∃ d : Cell H W,
      f (cell (D.hSource j)) = coreMaster d ∧ f (cell (D.hTarget j)) = coreMaster (next d) := by
    have hp : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) (f (hPort j)) := by
      refine ⟨_, ?_, hd (hPort j)⟩
      simpa only [roles, assignment_hPort, StructuralPhysicalTypes.schema] using hm (hPort j)
    exact horizontal_chain L S hmodules phase inner extraKind hq
      (hmaster (D.hSource j)) hp (hmaster (D.hTarget j))
      (hedges ((some 0), (cell (D.hSource j), hPort j))
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [hEdges, StructuralPhysicalTypes.schema]⟩)))
      (hedges ((some 1), (hPort j, cell (D.hTarget j)))
        (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [hEdges, StructuralPhysicalTypes.schema]⟩)))
  have hver (j : Fin v) : ∃ e : Event H W,
      f (cell (D.vSource j)) = coreMaster (before e) ∧
      f (cell (D.vTarget j)) = coreMaster (after e) := by
    have hs : DeclaredIn E G (StructuralPhysicalTypes.nonterminalMasters terminal)
        (f (cell (D.vSource j))) :=
      ⟨_, (Finset.mem_filter.mp (hcrole (D.vSource j))).2.1 j rfl, hd (cell (D.vSource j))⟩
    have ht : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial)
        (f (cell (D.vTarget j))) :=
      ⟨_, (Finset.mem_filter.mp (hcrole (D.vTarget j))).2.2 j rfl, hd (cell (D.vTarget j))⟩
    have hp : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) (f (vBPort j)) := by
      refine ⟨_, ?_, hd (vBPort j)⟩
      simpa only [roles, assignment_vBPort, StructuralPhysicalTypes.schema] using hm (vBPort j)
    exact vertical_chain L S hmodules phase inner extraKind hq hs hp ht
      (hedges ((some 2), (cell (D.vSource j), vBPort j))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [vEdges, StructuralPhysicalTypes.schema]⟩)))
      (hedges ((some 3), (cell (D.vTarget j), vBPort j))
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, by simp [vEdges, StructuralPhysicalTypes.schema]⟩)))
  have hc (i : Fin n) : ∃ d : Cell H W, f (cell i) = coreMaster d := by
    rcases hinc i with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
    · obtain ⟨d,hs,_⟩ := hhor j
      exact ⟨d,hs⟩
    · obtain ⟨d,_,ht⟩ := hhor j
      exact ⟨next d,ht⟩
    · obtain ⟨e,hs,_⟩ := hver j
      exact ⟨before e,hs⟩
    · obtain ⟨e,_,ht⟩ := hver j
      exact ⟨after e,ht⟩
  choose c hc using hc
  have hh (j : Fin h) : c (D.hTarget j) = next (c (D.hSource j)) := by
    obtain ⟨d,hs,ht⟩ := hhor j
    have hs' := coreMaster_injective ((hc (D.hSource j)).symm.trans hs)
    exact coreMaster_injective ((hc (D.hTarget j)).symm.trans ht) |>.trans (congrArg next hs'.symm)
  have hv (j : Fin v) : ∃ e : Event H W,
      c (D.vSource j) = before e ∧ c (D.vTarget j) = after e := by
    obtain ⟨e,hs,ht⟩ := hver j
    exact ⟨e, coreMaster_injective ((hc _).symm.trans hs), coreMaster_injective ((hc _).symm.trans ht)⟩
  have heq : (fun i => ks (cell i)) =
      (fun i => StructuralPhysicalTypes.master terminal (L.state (c i))) := by
    funext i
    have hk := kind_eq_of_declared L S hmodules phase inner extraKind hq (hd (cell i))
    rw [hc i] at hk
    exact hk.symm
  rw [heq]
  exact hlaw c hh hv

theorem window_free_of_grid (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3) {n h v : ℕ}
    (D : Window n h v) (allowed : Finset (Fin n → StructuralPhysicalTypes.Kind State terminal))
    (hinc : EveryCellIncident D) (hlaw : L.GridTableLaw D allowed) :
    Free E S.rootBlock (CausalWindowGrammar.family schema D allowed) G J :=
  (free_family_iff E S.rootBlock G J schema D allowed).mpr
    (table_law_of_grid L S hmodules phase inner extraKind hq D allowed hinc hlaw)

theorem tableFamily_free_of_grid (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3)
    (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
    (hinc : ∀ R ∈ rules, EveryCellIncident R.shape)
    (hlaw : ∀ R ∈ rules, L.GridTableLaw R.shape R.allowed) :
    Free E S.rootBlock (StructuralWindowCompiler.tableFamily terminal initial rules) G J := by
  induction rules with
  | nil => simp [StructuralWindowCompiler.tableFamily, Free]
  | cons R rules ih =>
    apply (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    exact ⟨window_free_of_grid L S hmodules phase inner extraKind hq J R.shape R.allowed
      (hinc R (by simp)) (hlaw R (by simp)),
      ih (fun T hT => hinc T (by simp [hT])) (fun T hT => hlaw T (by simp [hT]))⟩

theorem rules_free_of_grid (J : RGraph (Roots ⊕ (Vertex H W ⊕ Extra)) 3)
    (rules : List (StructuralWindowCompiler.Rule (StructuralPhysicalTypes.Kind State terminal)))
    (hinc : ∀ R ∈ rules, EveryCellIncident R.shape)
    (hlaw : ∀ R ∈ rules, L.GridTableLaw R.shape R.allowed) :
    Free E S.rootBlock (StructuralWindowCompiler.family terminal initial seedFlag rules) G J :=
  (DecodedPatternFamilies.free_union E S.rootBlock G J _ _).mpr
    ⟨causal_free L S hmodules phase inner extraKind hq J,
      tableFamily_free_of_grid L S hmodules phase inner extraKind hq J rules hinc hlaw⟩

end TuranUniversality.StructuralThree.CylinderReservoirLegality
