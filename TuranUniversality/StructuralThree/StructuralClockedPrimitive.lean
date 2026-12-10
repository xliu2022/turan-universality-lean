module

public import TuranUniversality.StructuralThree.StructuralClockedHistory
public import TuranUniversality.StructuralThree.StructuralSeedUniqueness
public import TuranUniversality.Computation.ClockedPrimitiveCoordinates

/-!
# An actual positive-budget product cylinder is primitive

The single-anchor rule and the physical budget force unique actual seed
vertices.  The full literal product history therefore has one wall block,
and every original declared state equals the canonical accepting history
rotated to its actual seed.  No single-wall or uniqueness assumption is
added to the forbidden-family readback.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedPrimitive

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralLegalCylinder StructuralClockedMachineSemantics
  StructuralClockedHistory StructuralTimeEnergy StructuralPhysicalDefect
  StructuralLocalCompiler StructuralEffectiveCompletion DecodedMatchingExtraction

universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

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
local notation "A" => history M input P E block H hH S hcover C

/-- The physical budget supplies every attachment incidence, and the
literal anchor rule excludes a second seed anywhere in this circle. -/
theorem unique_seed_of_budget (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ) : (A).UniqueSeed := by
  intro i j hi hj
  have hdecl (k : ℕ) := StructuralInputCylinder.rowState_declared term init mark P E block
    (tableRules M input) H hH S hcover C 0 k
  have hinit (k : ℕ) := StructuralInputCylinder.initial_rowState term init mark P E block
    (tableRules M input) H hH S hcover C k
  have hmem (k : ℕ) : (C.cylinder.row 0).vertex k ∈ S :=
    vertices_subset E (outer H) (masters term) S ((C.cylinder.row 0).mem k)
  have hsi := StructuralSeedUniqueness.seed_mem_of_declared term init mark P E block H hL S hcover
    (hmem i) (hdecl i) (hinit i) hi
  have hsj := StructuralSeedUniqueness.seed_mem_of_declared term init mark P E block H hL S hcover
    (hmem j) (hdecl j) (hinit j) hj
  have heq := StructuralSeedUniqueness.seeds_equal_of_budget term init mark P E block H hL S hcover
    x hx p u v γ hu hmass hγ hD hsi hsj ((C.cylinder.row 0).reachable i)
      ((C.cylinder.row 0).reachable j)
  apply (C.cylinder.row 0).distinct
  · change i % C.cylinder.width < (C.cylinder.row 0).length
    rw [C.cylinder.width_eq]
    exact Nat.mod_lt _ C.cylinder.width_pos
  · change j % C.cylinder.width < (C.cylinder.row 0).length
    rw [C.cylinder.width_eq]
    exact Nat.mod_lt _ C.cylinder.width_pos
  · rw [row_vertex_mod term init mark P E block H hC S hcover C,
      row_vertex_mod term init mark P E block H hC S hcover C]
    exact heq

/-- Every state of the whole original cylinder is the uniquely normalized
primitive accepting history.  The width, full step law, genuine input,
and exact seed rotation are all conclusions of the actual graph data. -/
theorem primitive_history_of_budget {b₀ b₁ : Data}
    (W : StructuralPhaseCompletion.Witness term init mark E block H S p c b₀ b₁)
    (hx : ∀ a, 0 ≤ x a) (u v γ : ℝ)
    (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v) (hγ : 128 * u * v < γ)
    (hD : D x < u * (x p)^3 / γ) :
    ∃ n, ∃ rows : Fin (C.cylinder.height + 1) → ClockedLocalSystem.Frame M n,
      n + 2 = C.cylinder.width ∧ C.cylinder.width ≤ C.cylinder.height ∧
      (rows 0).phase = .initial ∧ (rows (Fin.last C.cylinder.height)).phase = .terminal ∧
      (∀ t : Fin C.cylinder.height, (rows t.castSucc).FullStep (rows t.succ)) ∧
      StaticInput.Valid input (List.ofFn (rows 0).projectFrame.toFrame.static) ∧
      ∀ t i, ClockedLocalSystem.rotatedLabel rows t i =
        rawRow M input P E block H hH S hcover C t i.val := by
  have hs := history_seed_of_phase M input P E block H hH S hcover C W
  have huq := unique_seed_of_budget M input P E block H hH S hcover C hx u v γ hu hmass hγ hD
  obtain ⟨o, n, I⟩ := (A).interval_of_seed hs
  exact ⟨n, (A).wallFrame I, (A).primitive_width I huq, (A).width_le_height I huq,
    (A).wallFrame_initial I, (A).wallFrame_terminal I, (A).wallFrame_fullStep I, (A).wallFrame_valid I,
    (A).rotated_wallFrame_eq I hs huq⟩

end TuranUniversality.StructuralThree.StructuralClockedPrimitive
