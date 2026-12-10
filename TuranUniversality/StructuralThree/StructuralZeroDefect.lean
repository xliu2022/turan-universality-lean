module

public import TuranUniversality.StructuralThree.StructuralBudgetCompletion
public import TuranUniversality.StructuralThree.PhaseZeroEnergy

@[expose] public section

/-! # Zero physical defect forces exact actual transfer equations

No sign or ambient finiteness hypothesis is needed to separate the seven
physical defects or read their exact edge and grounded-incidence laws.
Every nonzero computational port has its actual unit-attached master.
-/

namespace TuranUniversality.Weighted.PartialMatching

open scoped BigOperators
universe u v
variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]
  {U : Finset A} {V : Finset B}

theorem gainDefect_eq_zero_iff (M : PartialMatching U V) (g : ℝ)
    (x : A → ℝ) (y : B → ℝ) :
    M.gainDefect g x y = 0 ↔
      (∀ p ∈ M.pairs, g*x p.1 = y p.2) ∧
      (∀ a ∈ U \ M.leftMatched, x a = 0) ∧
      (∀ b ∈ V \ M.rightMatched, y b = 0) := by
  have hp : 0 ≤ ∑ p ∈ M.pairs, (g*x p.1-y p.2)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ ∑ a ∈ U \ M.leftMatched, (x a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ ∑ b ∈ V \ M.rightMatched, (y b)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold gainDefect
  rw [add_eq_zero_iff_of_nonneg (add_nonneg hp hl) hr,
    add_eq_zero_iff_of_nonneg hp hl]
  simp only [Finset.sum_sq_eq_zero_iff, sub_eq_zero, and_assoc]

theorem gain_left_partner_of_nonzero (M : PartialMatching U V) (g : ℝ)
    (x : A → ℝ) (y : B → ℝ) (hzero : M.gainDefect g x y = 0)
    (a : A) (ha : a ∈ U) (hxa : x a ≠ 0) : ∃ b, (a,b) ∈ M.pairs := by
  by_contra hnot
  have hm : a ∉ M.leftMatched := by
    intro hm
    obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp hm
    exact hnot ⟨p.2,by simpa only [← hpa] using hp⟩
  exact hxa (((M.gainDefect_eq_zero_iff g x y).mp hzero).2.1 a
    (Finset.mem_sdiff.mpr ⟨ha,hm⟩))

theorem gain_right_partner_of_nonzero (M : PartialMatching U V) (g : ℝ)
    (x : A → ℝ) (y : B → ℝ) (hzero : M.gainDefect g x y = 0)
    (b : B) (hb : b ∈ V) (hyb : y b ≠ 0) : ∃ a, (a,b) ∈ M.pairs := by
  by_contra hnot
  have hm : b ∉ M.rightMatched := by
    intro hm
    obtain ⟨p,hp,hpb⟩ := Finset.mem_image.mp hm
    exact hnot ⟨p.1,by simpa only [← hpb] using hp⟩
  exact hyb (((M.gainDefect_eq_zero_iff g x y).mp hzero).2.2 b
    (Finset.mem_sdiff.mpr ⟨hb,hm⟩))

end TuranUniversality.Weighted.PartialMatching

namespace TuranUniversality.StructuralThree.StructuralZeroDefect

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect StructuralTimeEnergy ComputationalArrows

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "D" => totalDefect terminal initial seed P E block H hH S hcover
local notation "HM" => typedHorizontal terminal initial seed P E block H hH S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hH S hcover
local notation "JC" => jcMatching terminal initial seed P E block H hH S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hH S hcover

theorem module_zero (x : Data → ℝ) (hzero : D x = 0) (e : Module) :
    moduleDefect terminal initial seed P E block H hH S hcover x e = 0 := by
  apply le_antisymm _ (moduleDefect_nonneg terminal initial seed P E block H hH S hcover x e)
  simpa only [hzero] using
    StructuralBudgetCompletion.moduleDefect_le_total terminal initial seed P E block H hH S hcover x e

theorem jc_zero (x : Data → ℝ) (hzero : D x = 0) : (JC).defect x x = 0 := by
  simpa only [moduleDefect, Matrix.cons_val_zero] using
    module_zero terminal initial seed P E block H hH S hcover x hzero 0

theorem kc_zero (x : Data → ℝ) (hzero : D x = 0) : (KC).defect x x = 0 := by
  simpa [moduleDefect] using
    module_zero terminal initial seed P E block H hH S hcover x hzero 2

theorem phase_zero (x : Data → ℝ) (hzero : D x = 0) : (PS).defect x = 0 := by
  apply le_antisymm _ ((PS).defect_nonneg x)
  simpa only [hzero] using phaseDefect_le_total terminal initial seed P E block H hH S hcover x

theorem effective_zero (x : Data → ℝ) (hzero : D x = 0) :
    (HM).defect x x = 0 ∧ (VM).gainDefect 2 x x = 0 ∧
      (PhaseAttachment.attachment PS).defect x x = 0 := by
  have h := formalDefect_le_eight terminal initial seed P E block H hH S hcover x
  rw [hzero, mul_zero] at h
  have hH0 := (HM).defect_nonneg x x
  have hV0 := (VM).gainDefect_nonneg 2 x x
  have hA0 := (PhaseAttachment.attachment PS).defect_nonneg x x
  unfold formalDefect at h
  constructor
  · linarith
  constructor <;> linarith

theorem horizontal_weight_eq (x : Data → ℝ) (hzero : D x = 0)
    {a b : Data} (hab : (a,b) ∈ (HM).pairs) : x a = x b :=
  (((HM).defect_eq_zero_iff x x).mp
    (effective_zero terminal initial seed P E block H hH S hcover x hzero).1).1 _ hab

theorem vertical_weight_eq (x : Data → ℝ) (hzero : D x = 0)
    {a b : Data} (hab : (a,b) ∈ (VM).pairs) : x b = 2*x a :=
  ((((VM).gainDefect_eq_zero_iff 2 x x).mp
    (effective_zero terminal initial seed P E block H hH S hcover x hzero).2.1).1 _ hab).symm

theorem horizontal_port_weight_eq (x : Data → ℝ) (hzero : D x = 0)
    {a h : Data} (ha : a ∈ S) (hh : h ∈ S)
    (hJ : UnitJ E block (outer H) (schema terminal initial) a h) : x h = x a :=
  ((((JC).defect_eq_zero_iff x x).mp
    (jc_zero terminal initial seed P E block H hH S hcover x hzero)).1 _
      ((mem_jcMatching terminal initial seed P E block H hH S hcover a h).mpr ⟨ha,hh,hJ⟩)).symm

theorem output_port_weight_eq (x : Data → ℝ) (hzero : D x = 0)
    {a o : Data} (ha : a ∈ S) (ho : o ∈ S)
    (hK : UnitK E block (outer H) (schema terminal initial) a o) : x o = x a :=
  ((((KC).defect_eq_zero_iff x x).mp
    (kc_zero terminal initial seed P E block H hH S hcover x hzero)).1 _
      ((mem_kcMatching terminal initial seed P E block H hH S hcover a o).mpr ⟨ha,ho,hK⟩)).symm

/-- A nonzero horizontal port cannot constitute an auxiliary component:
it has a genuine attached master of exactly its weight. -/
theorem horizontal_port_has_master (x : Data → ℝ) (hzero : D x = 0)
    (h : Data) (hh : h ∈ vertices E (outer H) (horizontals terminal) S) (hxh : x h ≠ 0) :
    ∃ a ∈ S, UnitJ E block (outer H) (schema terminal initial) a h ∧ x a = x h := by
  obtain ⟨a,ha⟩ := PhaseZeroEnergy.right_partner_of_nonzero JC x
    (jc_zero terminal initial seed P E block H hH S hcover x hzero) h hh hxh
  have hm := (mem_jcMatching terminal initial seed P E block H hH S hcover a h).mp ha
  exact ⟨a,hm.1,hm.2.2,
    (horizontal_port_weight_eq terminal initial seed P E block H hH S hcover x hzero
      hm.1 hm.2.1 hm.2.2).symm⟩

theorem output_port_has_master (x : Data → ℝ) (hzero : D x = 0)
    (o : Data) (ho : o ∈ vertices E (outer H) (outputs terminal) S) (hxo : x o ≠ 0) :
    ∃ a ∈ S, UnitK E block (outer H) (schema terminal initial) a o ∧ x a = x o := by
  obtain ⟨a,ha⟩ := PhaseZeroEnergy.right_partner_of_nonzero KC x
    (kc_zero terminal initial seed P E block H hH S hcover x hzero) o ho hxo
  have hm := (mem_kcMatching terminal initial seed P E block H hH S hcover a o).mp ha
  exact ⟨a,hm.1,hm.2.2,
    (output_port_weight_eq terminal initial seed P E block H hH S hcover x hzero
      hm.1 hm.2.1 hm.2.2).symm⟩

end TuranUniversality.StructuralThree.StructuralZeroDefect
