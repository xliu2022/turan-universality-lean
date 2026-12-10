module

public import TuranUniversality.StructuralThree.ClockedCoreTables
public import TuranUniversality.StructuralThree.CylinderRootedLegality
public import TuranUniversality.Computation.ClockedPrefixCompleteness

@[expose] public section

/-! # True halting constructs legal physical cores with their energy bounds

The history, geometric boundary conditions, finite input tables, kernel,
and uniform signed estimate are all conclusions.  The resulting graphs
avoid the actual complete finite rooted family in each of the two phases.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedPhysicalCore

open Turing TuranUniversality.Computation
open CylinderPhysicalModel CylinderPhysicalTyping StructuralClockedMachineSemantics

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v w
variable {Γ : Type u} {Λ : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
variable (M : TM0.Machine Γ Λ) {n T : ℕ}
variable (rows : Fin (T + 1) → ClockedLocalSystem.Frame M n)
variable (h0 : (rows 0).phase = .initial)
variable (hlast : (rows (Fin.last T)).phase = .terminal)
variable (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))
variable (input : List Γ)
variable (hprefix : ∀ i : Fin (n + 2), LocalSystem.IsStart ((rows 0).label i).label →
  ∀ j : ℕ, j < (CausalLocalSystem.inputSymbols input).length →
    LocalSystem.staticPart ((rows 0).label ((finRotate (n + 2))^[j] i)).label =
      (CausalLocalSystem.inputSymbols input)[j]?)
variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots
  (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules
  ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed e)

include hprefix in
theorem rooted_free (phase : Bool) (hq : 0 < Fintype.card Roots)
    {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty) :
    RootedGraphPatterns.Free
      (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
        ClockedLocalSystem.initial ClockedLocalSystem.seed P (codePairs S.codes)
        S.rootBlock (tableRules M input))
      (SaturatedPresentation.graph (presentation M rows h0 hlast hstep S hmodules phase)) :=
  (labeling M rows h0 hlast hstep).rooted_free_of_grid S hmodules phase hq P hP
    (tableRules M input) (all_grid_laws M rows h0 hlast hstep input hprefix)

include hmodules in
/-- Both concrete phase cores exist for every real halting computation.
The finite graph legality and the analytic kernel certificate are supplied
by the same actual physical relations. -/
theorem exists_legal_cores_of_halts (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom)
    (hq : 0 < Fintype.card Roots) {q : ℕ} (P : RGraph (Fin q) 3) (hP : P.edges.Nonempty) :
    ∃ n T : ℕ, n + 2 ≤ T ∧
      ∃ C : Bool → SaturatedPresentation S (Vertex T (n + 2)) (Event T (n + 2)),
        ∀ phase : Bool,
          RootedGraphPatterns.Free
            (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
              ClockedLocalSystem.initial ClockedLocalSystem.seed P (codePairs S.codes)
              S.rootBlock (tableRules M input)) (SaturatedPresentation.graph (C phase)) ∧
          profile (payload : Vertex T (n + 2)) = 1 ∧
          (∀ v : Vertex T (n + 2), (1 / 6 : ℝ) ≤ profile v) ∧
          (∀ e : Fin 7, ((C phase).relation e).defect profile = 0) ∧
          (∀ x : Vertex T (n + 2) → ℝ, ∀ v : Vertex T (n + 2),
            (x v / profile v - x payload) ^ 2 ≤
              32 * CompletedProfile.totalDefect (C phase) x) := by
  obtain ⟨n, T, _, rows, h0, hlast, hstep, _, hprefix⟩ :=
    ClockedLocalSystem.exists_full_trace_of_halts M input hinput hhalts
  refine ⟨n, T, ClockedLocalSystem.trace_height_ge_width M rows h0 hlast hstep,
    presentation M rows h0 hlast hstep S hmodules, ?_⟩
  intro phase
  exact ⟨rooted_free M rows h0 hlast hstep input hprefix S hmodules phase hq P hP,
    physical_certificate M rows h0 hlast hstep S hmodules phase⟩

end TuranUniversality.StructuralThree.ClockedPhysicalCore
