module

public import TuranUniversality.StructuralThree.StructuralClockedPrimitive
public import TuranUniversality.Computation.ClockedAcceptingHistory

/-!
# Exact original-graph coordinates of the fixed canonical history

The existing physical budget proves that the entire actual cylinder is
primitive.  Its rows therefore form the unique accepting history.  This
file identifies them, point by point and with explicit finite-index
transport, with the one canonical history of the fixed machine and input.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedCanonical

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralClockedMachineSemantics StructuralClockedHistory
  StructuralPhysicalDefect DecodedMatchingExtraction

universe u v w z
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [Fintype Data] [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : Covered (outer H) S)
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed
    P E block H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input) H hH)
    S hcover x p c b)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E block (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init mark P E block H hC
local notation "D" => totalDefect term init mark P E block H hL S hcover

/-- Exact equality of every full declared state, with both dimensions
transported explicitly.  This is a conclusion of `matches_of_budget`. -/
def Matches (A : ClockedLocalSystem.AcceptingHistory M input) : Prop :=
  ∃ hw : A.interior + 2 = C.cylinder.width, ∃ hh : A.height = C.cylinder.height,
    ∀ t : Fin (C.cylinder.height + 1), ∀ i : Fin C.cylinder.width,
      ClockedLocalSystem.rotatedLabel A.rows (Fin.cast (congrArg (fun n => n + 1) hh.symm) t)
        (Fin.cast hw.symm i) = rawRow M input P E block H hH S hcover C t i.val

theorem matches_of_budget {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness term init mark E block H S p c b₀ b₁)
    (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ) :
    ∃ A : ClockedLocalSystem.AcceptingHistory M input, Matches M input P E block H hH S hcover C A := by
  obtain ⟨n, rows, hw, _, h0, ht, hs, hv, hr⟩ :=
    StructuralClockedPrimitive.primitive_history_of_budget M input P E block H hH S hcover C
      W hx u v γ hu hmass hγ hD
  refine ⟨⟨n, C.cylinder.height, rows, h0, ht, hs, hv⟩, hw, rfl, ?_⟩
  intro t i
  change ClockedLocalSystem.rotatedLabel rows t (Fin.cast hw.symm i) = _
  simpa only [Fin.val_cast] using hr t (Fin.cast hw.symm i)

/-- Every actual positive-budget accepting cylinder has exactly the
fixed canonical states, not merely the same width and height. -/
theorem canonical_matches_of_budget (hinput : input ≠ []) (hhalts : (TM0.eval M input).Dom)
    {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness term init mark E block H S p c b₀ b₁)
    (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ) :
    Matches M input P E block H hH S hcover C
      (ClockedLocalSystem.canonicalHistory M input hinput hhalts) := by
  obtain ⟨A, hA⟩ := matches_of_budget M input P E block H hH S hcover C W hx u v γ hu hmass hγ hD
  exact ClockedLocalSystem.accepting_history_eq_canonical M input hinput hhalts A ▸ hA

/-- The actual cylinder dimensions use the genuine first machine halting
time, which is unique by deterministic partial-function semantics. -/
theorem canonical_dimensions_of_budget {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness term init mark E block H S p c b₀ b₁)
    (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ) :
    ∃ k z, FunctionalTrace.Run (TM0.step M) k (TM0.init input) z ∧ TM0.step M z = none ∧
      C.cylinder.width = 2 * (k + 2) + input.length ∧
      C.cylinder.height = k + 2 + 2 * (C.cylinder.width - 1) := by
  obtain ⟨A, hw, hh, _⟩ := matches_of_budget M input P E block H hH S hcover C W hx u v γ hu hmass hγ hD
  obtain ⟨k, z, hr, hz, hn, hT⟩ := A.canonical_data
  refine ⟨k, z, hr, hz, ?_, ?_⟩ <;> omega

end TuranUniversality.StructuralThree.StructuralClockedCanonical
