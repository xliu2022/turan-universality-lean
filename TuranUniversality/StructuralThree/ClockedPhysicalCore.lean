module

public import TuranUniversality.StructuralThree.CylinderPhysicalPresentation
public import TuranUniversality.StructuralThree.CompletedStructuralOptimizer
public import TuranUniversality.Computation.ClockedTraceFlags

@[expose] public section

/-! # Actual clocked histories give physical cores with proved energy bounds

The seed column is obtained from the unique actual Start state and then
rotated to zero. The boundary flags and the height bound follow from the
literal clocked transition table and Mazoyer synchronization. Consequently
the optimizer receives an actual finite presentation, with no assumed
oscillation or kernel certificate.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedPhysicalCore

open Turing TuranUniversality.Computation
open CylinderPhysicalModel CylinderPhysicalTyping
open scoped BigOperators

universe u v w
variable {Γ : Type u} {Λ : Type v}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
variable (M : TM0.Machine Γ Λ) {n T : ℕ}
variable (rows : Fin (T + 1) → ClockedLocalSystem.Frame M n)
variable (h0 : (rows 0).phase = .initial)
variable (hlast : (rows (Fin.last T)).phase = .terminal)
variable (hstep : ∀ t : Fin T, (rows t.castSucc).FullStep (rows t.succ))

def labeling : Labeling (@ClockedLocalSystem.terminal Γ Λ)
    ClockedLocalSystem.initial ClockedLocalSystem.seed T (n + 2) where
  state c := ClockedLocalSystem.rotatedLabel rows c.1 c.2
  terminal_iff c := ClockedLocalSystem.rotated_terminal_iff rows hlast hstep c.1 c.2
  initial_iff c := ClockedLocalSystem.rotated_initial_iff rows h0 hstep c.1 c.2
  seed_iff c := ClockedLocalSystem.rotated_seed_iff rows h0 hstep c.1 c.2

variable {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots
  (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules
  ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed e)

/-- The actual finite physical primitive core, with all data vertices and
the two concrete phase choices. The inner payload score is supplied
separately to the completed optimizer. -/
def presentation (phase : Bool) : SaturatedPresentation S (Vertex T (n + 2)) (Event T (n + 2)) :=
  (labeling M rows h0 hlast hstep).presentation S hmodules phase ⟨∅, by simp⟩

theorem presentation_profile_zero (phase : Bool) (e : Fin 7) :
    ((presentation M rows h0 hlast hstep S hmodules phase).relation e).defect profile = 0 :=
  (labeling M rows h0 hlast hstep).presentation_profile_zero S hmodules phase _ e

theorem presentation_oscillation (phase : Bool) (x : Vertex T (n + 2) → ℝ)
    (v : Vertex T (n + 2)) :
    (x v / profile v - x payload) ^ 2 ≤
      32 * CompletedProfile.totalDefect (presentation M rows h0 hlast hstep S hmodules phase) x := by
  exact (labeling M rows h0 hlast hstep).presentation_oscillation S hmodules phase _
    (ClockedLocalSystem.trace_height_ge_width M rows h0 hlast hstep) x v

/-- All geometric hypotheses needed by the completed-profile uniqueness
theorem are conclusions about this actual constructed finite core. -/
theorem physical_certificate (phase : Bool) :
    profile (payload : Vertex T (n + 2)) = 1 ∧
    (∀ v : Vertex T (n + 2), (1 / 6 : ℝ) ≤ profile v) ∧
    (∀ e : Fin 7,
      ((presentation M rows h0 hlast hstep S hmodules phase).relation e).defect profile = 0) ∧
    (∀ x : Vertex T (n + 2) → ℝ, ∀ v : Vertex T (n + 2),
      (x v / profile v - x payload) ^ 2 ≤
        32 * CompletedProfile.totalDefect (presentation M rows h0 hlast hstep S hmodules phase) x) := by
  refine ⟨profile_payload, fun v => ?_,
    presentation_profile_zero M rows h0 hlast hstep S hmodules phase,
    presentation_oscillation M rows h0 hlast hstep S hmodules phase⟩
  exact le_trans (by norm_num) (profile_ge_one v)

variable [Nonempty (Roots ⊕ StructuralPhysicalTypes.Kind
  (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal)]

/-- A real accepting clocked frame history yields a unique completed
optimizer for each of its two actual phase choices. Only the fixed macro
conditions and the positive inner gain remain as numerical inputs. -/
theorem exists_unique_completed_optimizer (phase : Bool) (ε u κ : ℝ) (L : ℕ)
    (h : StructuralBlockParameters.Conditions ClockedLocalSystem.terminal S ε u L)
    (hu : 0 < u) (huε : u ≤ 1 / 6 - ε) (hκ : 0 < κ) (hκu : κ ≤ u) :
    ∃! p : CompletedProfile.Coord Roots (Vertex T (n + 2))
        (StructuralPhysicalTypes.Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal) → ℝ,
      ProbabilityWeights p ∧ ∀ q, ProbabilityWeights q →
        CompletedProfile.score (presentation M rows h0 hlast hstep S hmodules phase) payload κ q ≤
          CompletedProfile.score (presentation M rows h0 hlast hstep S hmodules phase) payload κ p := by
  obtain ⟨ho, hφ, hzero, hosc⟩ := physical_certificate M rows h0 hlast hstep S hmodules phase
  exact CompletedProfile.exists_unique_structural_maximizer ClockedLocalSystem.terminal S
    ε u L h hu huε (presentation M rows h0 hlast hstep S hmodules phase) payload
    profile hφ ho hzero hosc κ hκ hκu

end TuranUniversality.StructuralThree.ClockedPhysicalCore
