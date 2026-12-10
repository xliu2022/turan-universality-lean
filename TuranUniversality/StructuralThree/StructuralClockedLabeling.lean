module

public import TuranUniversality.StructuralThree.StructuralClockedPrimitive
public import TuranUniversality.StructuralThree.StructuralCylinderEmbedding
public import TuranUniversality.StructuralThree.CylinderPhysicalTyping

/-!
# The original cylinder supplies its exact physical labeling

Initial and terminal flags are read from the actual product transitions.
The actual unique anchor supplies the seed flag.  The resulting physical
types are precisely the singleton declarations of the injected original
masters and ports.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedLabeling

open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralClockedMachineSemantics StructuralClockedHistory

universe u v w z
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "mark" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)

variable (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b : Data}
  (C : Certificate ClockedLocalSystem.terminal ClockedLocalSystem.initial ClockedLocalSystem.seed
    P E block H
    (StructuralWindowCompiler.causal_avoidance ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input) H hH)
    S hcover x p c b)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  term init mark P E block (tableRules M input) H hH
local notation "A" => history M input P E block H hH S hcover C
local notation "raw" => rawRow M input P E block H hH S hcover C

theorem raw_initial_iff (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    init (raw t i) = true ↔ t = 0 := by
  simp only [ClockedLocalSystem.initial, beq_iff_eq]
  constructor
  · intro ht
    by_contra hn
    have hpos : 0 < t.val := by
      by_contra h
      exact hn (Fin.ext (show t.val = 0 by omega))
    let j : Fin C.cylinder.height := ⟨t.val - 1, by omega⟩
    have hj : j.succ = t := Fin.ext (by change t.val - 1 + 1 = t.val; omega)
    have he := ClockedLocalSystem.evolution_target_noninitial M ((A).centered_evolution j i)
    exact he (by simpa only [hj, history] using ht)
  · rintro rfl
    exact (A).initial i

theorem raw_terminal_iff (t : Fin (C.cylinder.height + 1)) (i : ℕ) :
    term (raw t i) = true ↔ t = Fin.last C.cylinder.height := by
  simp only [ClockedLocalSystem.terminal, beq_iff_eq]
  constructor
  · intro ht
    by_contra hn
    have hlt : t.val < C.cylinder.height := by
      by_contra h
      exact hn (Fin.ext (show t.val = C.cylinder.height by omega))
    let j : Fin C.cylinder.height := ⟨t.val, hlt⟩
    exact ClockedLocalSystem.terminal_no_successor M ht ((A).centered_evolution j i)
  · rintro rfl
    exact (A).terminal i

theorem cellState_eq_raw (t : Fin (C.cylinder.height + 1)) (i : Fin C.cylinder.width) :
    StructuralCylinderPorts.cellState term init mark P E block H hC S hcover C (t, i) = raw t i.val := by
  change StructuralLegalCylinder.state term init mark P E block H hC S hcover C (t, i) =
    StructuralLegalCylinder.state term init mark P E block H hC S hcover C
      (t, ⟨i.val % C.cylinder.width, Nat.mod_lt _ C.cylinder.width_pos⟩)
  congr 1
  apply Prod.ext
  · rfl
  · apply Fin.ext
    exact (Nat.mod_eq_of_lt i.isLt).symm

variable [NeZero C.cylinder.width]
  (hseed : ClockedLocalSystem.seed (rawRow M input P E block H hH S hcover C 0 0) = true)
  (hunique : (history M input P E block H hH S hcover C).UniqueSeed)

include hseed hunique in
theorem raw_seed_iff (t : Fin (C.cylinder.height + 1)) (i : Fin C.cylinder.width) :
    mark (raw t i.val) = true ↔ t = 0 ∧ i = 0 := by
  constructor
  · intro hs
    have hp := (ClockedLocalSystem.seed_eq_true_iff _).mp hs |>.1
    have hi : init (raw t i.val) = true := by simpa only [ClockedLocalSystem.initial, beq_iff_eq] using hp
    have ht := (raw_initial_iff M input P E block H hH S hcover C t i.val).mp hi
    subst t
    have hm := hunique i.val 0 hs hseed
    have hz : i.val = 0 := by simpa only [Nat.mod_eq_of_lt i.isLt, Nat.zero_mod] using hm
    exact ⟨rfl, Fin.ext hz⟩
  · rintro ⟨rfl, rfl⟩
    exact hseed

noncomputable def labeling : CylinderPhysicalTyping.Labeling term init mark C.cylinder.height C.cylinder.width where
  state v := raw v.1 v.2.val
  terminal_iff v := raw_terminal_iff M input P E block H hH S hcover C v.1 v.2.val
  initial_iff v := raw_initial_iff M input P E block H hH S hcover C v.1 v.2.val
  seed_iff v := raw_seed_iff M input P E block H hH S hcover C hseed hunique v.1 v.2

theorem physicalKind_eq_labeling (v : CylinderPhysicalModel.Vertex C.cylinder.height C.cylinder.width) :
    StructuralCylinderEmbedding.physicalKind term init mark P E block H hC S hcover C v =
      (labeling M input P E block H hH S hcover C hseed hunique).kind v := by
  rcases v with v | v | v | i
  · exact congrArg (master term) (cellState_eq_raw M input P E block H hH S hcover C v.1 v.2)
  · exact congrArg (horizontal term) (cellState_eq_raw M input P E block H hH S hcover C v.1 v.2)
  · apply congrArg (output term)
    apply Subtype.ext
    exact cellState_eq_raw M input P E block H hH S hcover C v.1.castSucc v.2
  · rfl

end TuranUniversality.StructuralThree.StructuralClockedLabeling
