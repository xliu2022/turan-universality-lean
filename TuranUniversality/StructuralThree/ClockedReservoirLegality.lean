module

public import TuranUniversality.StructuralThree.CylinderReservoirWindows
public import TuranUniversality.StructuralThree.ClockedCoreTables

@[expose] public section

/-! # Actual clocked cores with arbitrary isolated reservoir vertices

All interpreter windows have an arrow incident to every cell.  Consequently
the full finite decoded grammar remains free after adding any finite set of
isolated reservoir vertices of arbitrary prescribed types.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedPhysicalCore

open Turing TuranUniversality.Computation
open CylinderPhysicalModel CylinderPhysicalTyping StructuralClockedMachineSemantics
open CausalWindowGrammar StructuralMachineWindows DecodedGuardedPatterns

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v w z
variable {Γ : Type u} {Λ : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
variable (M : TM0.Machine Γ Λ) {n T : ℕ}
variable (rows : Fin (T + 1) → ClockedLocalSystem.Frame M n)
variable (h0 : (rows 0).phase = .initial)
variable (hlast : (rows (Fin.last T)).phase = .terminal)
variable (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))
variable (input : List Γ)

theorem tableRules_incident (R : StructuralWindowCompiler.Rule
    (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal))
    (hR : R ∈ tableRules M input) : CylinderReservoirLegality.EveryCellIncident R.shape := by
  simp only [tableRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact CylinderReservoirLegality.prefix_incident 1 (by decide)
  · exact CylinderReservoirLegality.radiusOne_incident
  · change CylinderReservoirLegality.EveryCellIncident
      (prefixWindow (CausalLocalSystem.inputSymbols input).length)
    apply CylinderReservoirLegality.prefix_incident
    simp [CausalLocalSystem.inputSymbols]

variable (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
  ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
    LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
      (CausalLocalSystem.inputSymbols input)[j]?)
variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots
  (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules
  ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed e)
variable {Extra : Type z} [Fintype Extra] [DecidableEq Extra]
variable (phase : Bool) (extraKind : Extra →
  StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)
variable (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph
  (SaturatedReservoirExtension.presentation (presentation M rows h0 hlast hstep S hmodules phase) extraKind)
local notation "E" => codePairs S.codes

include hprefix hq

theorem reservoir_rules_free (J : RGraph (Roots ⊕ (Vertex T (n + 2) ⊕ Extra)) 3) :
    Free E S.rootBlock
      (StructuralWindowCompiler.family ClockedLocalSystem.terminal ClockedLocalSystem.initial
        ClockedLocalSystem.seed (tableRules M input)) G J :=
  CylinderReservoirLegality.rules_free_of_grid (labeling M rows h0 hlast hstep)
    S hmodules phase _ extraKind hq J (tableRules M input)
    (tableRules_incident M input) (all_grid_laws M rows h0 hlast hstep input hprefix)

theorem reservoir_rooted_free {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty) :
    RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
        ClockedLocalSystem.initial ClockedLocalSystem.seed P E S.rootBlock (tableRules M input)) G := by
  have houter : RootShadow.IsOuter G :=
    SaturatedReservoirExtension.isOuter (presentation M rows h0 hlast hstep S hmodules phase) extraKind
  have ho : RootedGraphSplit.outer G = G := by
    apply RGraph.ext
    ext e
    rw [RootedGraphSplit.mem_outer]
    refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
    obtain ⟨r,hr⟩ := houter e he
    exact ⟨r, Finset.mem_toLeft.mpr hr⟩
  have hi : (RootedGraphSplit.inner G).edges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨r,hr⟩ := houter e (RootedGraphSplit.inner_edges_subset G he)
    have hl := ((GuardedEndpointModel.mem_innerPart G e).mp he).2
    have hm := Finset.mem_toLeft.mpr hr
    simp only [hl, Finset.notMem_empty] at hm
  have hu : RootedGraphSplit.endpointData G = ∅ := by
    simp [RootedGraphSplit.endpointData, InnerEndpoints.endpoints, hi]
    rfl
  apply (StructuralWindowCompiler.model_iff ClockedLocalSystem.terminal
    ClockedLocalSystem.initial ClockedLocalSystem.seed P E S.rootBlock (tableRules M input) G).mpr
  rw [ho]
  apply DecodedModelNormalization.of_conditions
  · exact RootedGraphSplit.endpointData_eq G
  · rintro ⟨f,hf⟩
    obtain ⟨e,he⟩ := hP
    have hh := hf e he
    rw [hi] at hh
    exact Finset.notMem_empty _ hh
  · exact houter
  · simp [RootShadowEndpointBridge.ShadowIndependent, hu]
  · simp [hu]
  · exact reservoir_rules_free M rows h0 hlast hstep input hprefix S hmodules phase extraKind hq _
  · intro a
    rw [SaturatedPresentation.graph_declared _ hq]
    exact Finset.singleton_nonempty _

end TuranUniversality.StructuralThree.ClockedPhysicalCore
