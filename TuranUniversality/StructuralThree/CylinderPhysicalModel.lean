module

public import TuranUniversality.StructuralThree.CompletedPhysicalRelations
public import TuranUniversality.StructuralThree.CylinderNormalizedEnergy

@[expose] public section

/-! # The actual finite physical carrier of a completed cylinder

There is one master and horizontal port at every cell, an output port
at every nonterminal cell, one payload, and two phase ports. All six copy
relations and the two-leaf time relation are constructed as finite
matchings and a finite star forest. No energy or kernel claim is stored
as a field of the model.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalModel

open Weighted CompletedPhysicalRelations CylinderNormalizedEnergy
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

abbrev Cell (H W : ℕ) := Fin (H + 1) × Fin W
abbrev Event (H W : ℕ) := Fin H × Fin W
abbrev Vertex (H W : ℕ) := Cell H W ⊕ (Cell H W ⊕ (Event H W ⊕ Fin 3))

variable {H W : ℕ}

def master (c : Cell H W) : Vertex H W := .inl c
def horizontal (c : Cell H W) : Vertex H W := .inr (.inl c)
def output (c : Event H W) : Vertex H W := .inr (.inr (.inl c))
def payload : Vertex H W := .inr (.inr (.inr 0))
def phasePort (i : Fin 2) : Vertex H W := .inr (.inr (.inr i.succ))

theorem master_injective : Function.Injective (@master H W) := Sum.inl_injective
theorem horizontal_injective : Function.Injective (@horizontal H W) :=
  Sum.inr_injective.comp Sum.inl_injective
theorem output_injective : Function.Injective (@output H W) :=
  Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
theorem phasePort_injective : Function.Injective (@phasePort H W) := by
  intro i j h
  have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
  exact Fin.succ_injective _ h'

def before (c : Event H W) : Cell H W := (c.1.castSucc, c.2)
def after (c : Event H W) : Cell H W := (c.1.succ, c.2)

theorem before_injective : Function.Injective (@before H W) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg (fun c : Cell H W => c.1.val) h))
    (congrArg (fun c : Cell H W => c.2) h)

theorem after_injective : Function.Injective (@after H W) := by
  intro a b h
  exact Prod.ext (Fin.ext (Nat.add_right_cancel
    (congrArg (fun c : Cell H W => c.1.val) h))) (congrArg (fun c : Cell H W => c.2) h)

def next [NeZero W] (c : Cell H W) : Cell H W := (c.1, c.2 + 1)

theorem next_injective [NeZero W] : Function.Injective (@next H W _) := by
  intro a b h
  apply Prod.ext
  · simpa only [next] using congrArg (fun c : Cell H W => c.1) h
  · exact add_right_cancel (congrArg (fun c : Cell H W => c.2) h)

def Jc : PartialMatching (image (@master H W)) (image (@horizontal H W)) :=
  matching master horizontal master_injective horizontal_injective

def Rc [NeZero W] : PartialMatching (image (@horizontal H W))
    (image (fun c : Cell H W => master (next c))) :=
  matching horizontal (fun c => master (next c)) horizontal_injective
    (master_injective.comp next_injective)

def Kc : PartialMatching (image (fun c : Event H W => master (before c)))
    (image (@output H W)) :=
  matching (fun c => master (before c)) output
    (master_injective.comp before_injective) output_injective

def time : StarForest (image (fun c : Event H W => master (after c)))
    (image (fun c => horizontal (before c)) ∪ image output) (Event H W) :=
  timeStars (fun c => master (after c)) (fun c => horizontal (before c)) output
    (master_injective.comp after_injective) (horizontal_injective.comp before_injective)
    output_injective (by intro i j; simp [master, horizontal])
    (by intro i j; simp [master, output]) (by intro i j; simp [horizontal, output])

def seed [NeZero W] : Vertex H W := master (0, 0)

def phaseSource [NeZero W] (i : Fin 2) : Vertex H W :=
  if i = 0 then payload else seed

theorem phaseSource_injective [NeZero W] : Function.Injective (@phaseSource H W _) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [phaseSource, payload, seed, master]

def J [NeZero W] : PartialMatching (image (@phaseSource H W _)) (image (@phasePort H W)) :=
  matching phaseSource phasePort phaseSource_injective phasePort_injective

def F [NeZero W] : PartialMatching (image (@phaseSource H W _))
    (image (fun i : Fin 2 => @phasePort H W (i + 1))) :=
  matching phaseSource (fun i => phasePort (i + 1)) phaseSource_injective
    (phasePort_injective.comp (fun _ _ h => add_right_cancel h))

def phaseWeights [NeZero W] (x : Vertex H W → ℝ) : Fin 4 → ℝ :=
  ![x payload, x seed, x (phasePort 0), x (phasePort 1)]

theorem J_defect [NeZero W] (x : Vertex H W → ℝ) :
    J.defect x x = PhaseTemplates.dJ (phaseWeights x) := by
  rw [J, matching_defect]
  simp [Fin.sum_univ_two, phaseSource, phaseWeights, PhaseTemplates.dJ]

theorem F_defect [NeZero W] (x : Vertex H W → ℝ) :
    F.defect x x = PhaseTemplates.dF (phaseWeights x) := by
  rw [F, matching_defect]
  simp [Fin.sum_univ_two, phaseSource, phaseWeights, PhaseTemplates.dF]

/-- The last three summands are the actual J, F and phase-selected G
matching defects. The first four are the computational relations. -/
def defect [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) : ℝ :=
  Jc.defect x x + Rc.defect x x + Kc.defect x x + time.defect x +
    (J.defect x x + F.defect x x + if phase then F.defect x x else J.defect x x)

def phaseDefect [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) : ℝ :=
  (PhaseTemplates.system phase).defect (phaseWeights x)

theorem phaseDefect_eq [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    phaseDefect phase x =
      J.defect x x + F.defect x x + if phase then F.defect x x else J.defect x x := by
  cases phase <;> simp [phaseDefect, PhaseRelations.System.defect,
    PhaseTemplates.system, PhaseTemplates.J_defect, PhaseTemplates.F_defect, J_defect, F_defect]

theorem phaseDefect_nonneg [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    0 ≤ phaseDefect phase x := (PhaseTemplates.system phase).defect_nonneg _

theorem defect_nonneg [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    0 ≤ defect phase x := by
  rw [defect, ← phaseDefect_eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (Jc.defect_nonneg x x)
    (Rc.defect_nonneg x x)) (Kc.defect_nonneg x x)) (time.defect_nonneg x))
      (phaseDefect_nonneg phase x)

def wrap (n : ℕ) [NeZero n] (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (NeZero.pos n)⟩

@[simp] theorem wrap_val (n : ℕ) [NeZero n] (i : Fin n) : wrap n i.val = i := by
  apply Fin.ext
  simp [wrap, Nat.mod_eq_of_lt i.isLt]

theorem wrap_succ (n : ℕ) [NeZero n] (i : ℕ) : wrap n (i + 1) = wrap n i + 1 := by
  apply Fin.ext
  exact Nat.add_mod i 1 n

def masterArray [NeZero W] (x : Vertex H W → ℝ) (t i : ℕ) : ℝ :=
  x (master (wrap (H + 1) t, wrap W i))

def horizontalArray [NeZero W] (x : Vertex H W → ℝ) (t i : ℕ) : ℝ :=
  x (horizontal (wrap (H + 1) t, wrap W i))

def outputArray [NeZero H] [NeZero W] (x : Vertex H W → ℝ) (t i : ℕ) : ℝ :=
  x (output (wrap H t, wrap W i))

@[simp] theorem masterArray_cell [NeZero W] (x : Vertex H W → ℝ) (c : Cell H W) :
    masterArray x c.1.val c.2.val = x (master c) := by simp [masterArray]

@[simp] theorem horizontalArray_cell [NeZero W] (x : Vertex H W → ℝ) (c : Cell H W) :
    horizontalArray x c.1.val c.2.val = x (horizontal c) := by simp [horizontalArray]

@[simp] theorem outputArray_event [NeZero H] [NeZero W]
    (x : Vertex H W → ℝ) (c : Event H W) :
    outputArray x c.1.val c.2.val = x (output c) := by simp [outputArray]

theorem rectangle_fin (T W : ℕ) (f : ℕ → ℕ → ℝ) :
    rectangle T W f = ∑ c : Fin T × Fin W, (f c.1.val c.2.val) ^ 2 := by
  rw [Fintype.sum_prod_type]
  symm
  calc
    (∑ t : Fin T, ∑ i : Fin W, (f t.val i.val) ^ 2) =
        ∑ t : Fin T, ∑ i ∈ Finset.range W, (f t.val i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      exact Fin.sum_univ_eq_sum_range (fun i => (f t.val i) ^ 2) W
    _ = _ := Fin.sum_univ_eq_sum_range (fun t => ∑ i ∈ Finset.range W, (f t i) ^ 2) T

theorem Jc_defect [NeZero W] (x : Vertex H W → ℝ) :
    Jc.defect x x = copyHorizontal H W (masterArray x) (horizontalArray x) := by
  rw [Jc, matching_defect, copyHorizontal, rectangle_fin]
  apply Finset.sum_congr rfl
  intro c _
  simp

theorem Rc_defect [NeZero W] (x : Vertex H W → ℝ) :
    Rc.defect x x = nextHorizontal H W (masterArray x) (horizontalArray x) := by
  rw [Rc, matching_defect, nextHorizontal, rectangle_fin]
  apply Finset.sum_congr rfl
  intro c _
  simp [masterArray, horizontalArray, next, wrap_succ]

theorem Kc_defect [NeZero H] [NeZero W] (x : Vertex H W → ℝ) :
    Kc.defect x x = copyOutput H W (masterArray x) (outputArray x) := by
  rw [Kc, matching_defect, copyOutput, rectangle_fin]
  apply Finset.sum_congr rfl
  intro c _
  have hwrap : wrap (H + 1) c.1.val = c.1.castSucc := wrap_val (H + 1) c.1.castSucc
  simp [masterArray, outputArray, before, hwrap]

theorem time_defect [NeZero H] [NeZero W] (x : Vertex H W → ℝ) :
    time.defect x = timeError H W (masterArray x) (horizontalArray x) (outputArray x) := by
  rw [time, timeStars_defect, timeError, rectangle_fin]
  apply Finset.sum_congr rfl
  intro c _
  have hbefore : wrap (H + 1) c.1.val = c.1.castSucc := wrap_val (H + 1) c.1.castSucc
  have hafter : wrap (H + 1) (c.1.val + 1) = c.1.succ := wrap_val (H + 1) c.1.succ
  simp only [masterArray, horizontalArray, outputArray, hbefore, hafter, wrap_val,
    before, after]
  ring

/-- The literal seven-relation defect is exactly the arithmetic energy
used in the uniform signed cylinder estimate. -/
theorem defect_formula [NeZero H] [NeZero W] (phase : Bool) (x : Vertex H W → ℝ) :
    defect phase x = copyHorizontal H W (masterArray x) (horizontalArray x) +
      nextHorizontal H W (masterArray x) (horizontalArray x) +
      copyOutput H W (masterArray x) (outputArray x) +
      timeError H W (masterArray x) (horizontalArray x) (outputArray x) + phaseDefect phase x := by
  rw [defect, Jc_defect, Rc_defect, Kc_defect, time_defect, phaseDefect_eq]

end TuranUniversality.StructuralThree.CylinderPhysicalModel
