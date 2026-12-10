module

public import TuranUniversality.StructuralThree.StructuralRowEnergy

/-! # Complete terminal-directed arrays from arbitrary heavy masters -/

@[expose] public section

namespace TuranUniversality.StructuralThree.FiniteHorizontalCycles

open scoped BigOperators
open Weighted
universe u
variable {Data : Type u} [DecidableEq Data] {U : Finset Data}

omit [DecidableEq Data] in
theorem Cycle.vertex_eq_of_start_eq {H : PartialMatching U U} {Reach Reach' : Data → Prop}
    {a b : Data} (C : Cycle H Reach a) (Q : Cycle H Reach' b) (h : a = b) (i : ℕ) :
    C.vertex i = Q.vertex i := by
  subst b
  exact C.vertex_unique Q i

omit [DecidableEq Data] in
theorem Cycle.length_eq_of_start_eq {H : PartialMatching U U} {Reach Reach' : Data → Prop}
    {a b : Data} (C : Cycle H Reach a) (Q : Cycle H Reach' b) (h : a = b) :
    C.length = Q.length := by
  subst b
  exact C.length_unique Q

theorem Cycle.mass_bound [Fintype Data] {H : PartialMatching U U} {Reach : Data → Prop}
    {a : Data} (C : Cycle H Reach a) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (r : ℝ) (hr : ∀ i, r ≤ x (C.vertex i)) : (C.length : ℝ) * r ≤ ∑ a, x a := by
  have h := Finset.sum_le_sum (s := C.vertices) (f := fun _ => r) (g := x) (by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact hr i)
  simp only [Finset.sum_const, nsmul_eq_mul, C.card_vertices] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hx a))

end TuranUniversality.StructuralThree.FiniteHorizontalCycles

namespace TuranUniversality.StructuralThree.StructuralForwardRows

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralPhysicalDefect StructuralTimeEnergy StructuralPositiveGain
  StructuralEffectiveCompletion StructuralBudgetCompletion StructuralCausalCylinder
  FiniteHorizontalCycles

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

set_option backward.isDefEq.respectTransparency false

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "D" => totalDefect terminal initial seed P E block H hL S hcover
local notation "N" => fullNetwork terminal initial seed P E block H hL S hcover
local notation "HM" => typedHorizontal terminal initial seed P E block H hL S hcover
local notation "VM" => typedVertical terminal initial seed P E block H hL S hcover
local notation "Masters" => vertices E (outer H) (masters terminal) S

theorem terminal_array (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0) (a : Data) (ha : a ∈ Masters) (hxa : 0 < x a)
    (hD : D x < (x a)^3 / 256) :
    ∃ b, ∃ C : FiniteCausalCylinder.Cylinder HM VM ((N).Reachable a) a b,
      masterFlag terminal E H terminal b = true ∧
      ∀ t i, x a / 2 < x ((C.row t).vertex i) := by
  classical
  obtain ⟨s, hs⟩ := declared_of_master_mem terminal E H S ha
  have hbudget : D x < 1 * (x a)^3 / 256 := by simpa only [one_mul] using hD
  obtain ⟨b, t, ht, hbs, path, _, _, hsteps, _⟩ :=
    StructuralCausalTermination.terminal_path_of_reachable terminal initial seed P E block H hL S hcover
      x hx a 1 hxa (by norm_num) hmass
      (causalNetwork_small_of_budget terminal initial seed P E block H hL S hcover
        x a 1 1 256 hsupport hxa (by norm_num) (by norm_num) (by norm_num) hbudget) hs (.refl)
  let spine : Fin (path.length + 1) → Data := fun i => path.getVert i.val
  have hfirst : spine 0 = a := path.getVert_zero
  have hlast : spine (Fin.last path.length) = b := path.getVert_length
  have hspine (i : Fin path.length) : (spine i.castSucc, spine i.succ) ∈ (VM).pairs :=
    (mem_typedVertical terminal initial seed P E block H hL S hcover _ _).mpr (hsteps i)
  have hmaster (i : Fin (path.length + 1)) : spine i ∈ Masters := by
    induction i using Fin.induction with
    | zero => simpa only [hfirst] using ha
    | succ i _ => exact vertical_target_master terminal initial seed P E block H hH S hcover (hspine i)
  have hreachable (i : Fin (path.length + 1)) : (N).Reachable a (spine i) := by
    have hr := FiniteCausalCylinder.fin_chain_reachable spine
      (fun i => vertical_step terminal initial seed P E block H hL S hcover (hspine i))
      0 i (Fin.zero_le i)
    change Relation.ReflTransGen (N).Step a (spine i)
    simpa only [hfirst] using hr
  have hcycles (i : Fin (path.length + 1)) :
      ∃ C : Cycle HM ((N).Reachable a) (spine i), C.length ≤ S.card ∧
        ∀ j, x a / 2 < x (C.vertex j) :=
    cycle_of_budget terminal initial seed P E block H hL S hcover
      x hx a 1 1 256 (by norm_num) hmass (by norm_num) hbudget (spine i) (hmaster i) (hreachable i)
  choose row hlength hweight using hcycles
  have hout (c : Data) (hc : c ∈ Masters) (hr : (N).Reachable a c)
      (hf : masterFlag terminal E H terminal c = false) : ∃ d, (c, d) ∈ (VM).pairs :=
    (reachable_of_budget terminal initial seed P E block H hL S hcover
      x hx a 1 1 256 (by norm_num) hmass (by norm_num) hbudget c hr).1.vertical_source
      (nonterminal_mem_of_flag terminal E H S hc hf)
  let C : FiniteCausalCylinder.Cylinder HM VM ((N).Reachable a) a b := by
    simpa only [hfirst, hlast] using FiniteCausalCylinder.of_rows
      (masterFlag terminal E H terminal)
      (actual_commutes terminal initial seed P E block H hH S hcover)
      (actual_flag_preservation terminal initial seed P E block H hH S hcover).1 hout
      (fun c d h => vertical_source_flag terminal initial seed P E block H hH S hcover h)
      spine row hspine
  refine ⟨b, C, (masterFlag_declared terminal E H terminal hbs).trans ht, ?_⟩
  intro t i
  exact (reachable_of_budget terminal initial seed P E block H hL S hcover
    x hx a 1 1 256 (by norm_num) hmass (by norm_num) hbudget _ ((C.row t).reachable i)).2

end TuranUniversality.StructuralThree.StructuralForwardRows
