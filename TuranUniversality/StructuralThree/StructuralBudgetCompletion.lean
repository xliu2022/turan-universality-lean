module

public import TuranUniversality.StructuralThree.StructuralPositiveGain
public import TuranUniversality.StructuralThree.StructuralEffectiveCompletion
public import TuranUniversality.StructuralThree.MatchingPortBounds

@[expose] public section

/-! # Physical budgets complete rows and give positive physical ports

The actual seven-module defect alone supplies the effective energy gate.
Every reachable master therefore lies on a genuine finite horizontal row,
and its actual unit-copy ports have at least one quarter of the marked
payload mass. No row, port, or separate energy comparison is assumed.
-/

namespace TuranUniversality.StructuralThree.StructuralBudgetCompletion

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralPhysicalDefect StructuralTimeEnergy StructuralPositiveGain
  StructuralEffectiveCompletion ComputationalArrows

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

local notation "D" => totalDefect terminal initial seed P E block H hH S hcover
local notation "N" => fullNetwork terminal initial seed P E block H hH S hcover
local notation "HM" => typedHorizontal terminal initial seed P E block H hH S hcover
local notation "JC" => jcMatching terminal initial seed P E block H hH S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hH S hcover

omit [Fintype Data] in
theorem moduleDefect_le_total (x : Data → ℝ) (e : Module) :
    moduleDefect terminal initial seed P E block H hH S hcover x e ≤ D x := by
  rw [← sum_moduleDefect]
  exact Finset.single_le_sum
    (fun e _ => moduleDefect_nonneg terminal initial seed P E block H hH S hcover x e)
    (Finset.mem_univ e)

theorem totalDefect_lt_quadratic (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ) :
    D x < (x p)^2/128 := by
  have ha := payload_pos_of_budget terminal initial seed P E block H hH S hcover
    x p u γ (hx p) hD
  have hav : x p ≤ v :=
    (Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)).trans hmass
  exact MatchingPortBounds.quadratic_of_cubic_budget (x p) u v γ (D x) ha hu hav hγ hD

/-- Completeness of every named incidence and the half-mass estimate
now follow directly from the physical cubic budget. -/
theorem reachable_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ)
    (a : Data) (hreach : (N).Reachable p a) :
    IncidenceComplete terminal initial seed P E block H hH S hcover a ∧ x p/2 < x a := by
  have ha := payload_pos_of_budget terminal initial seed P E block H hH S hcover
    x p u γ (hx p) hD
  have hv : 0 < v := ha.trans_le
    ((Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)).trans hmass)
  exact reachable_completion terminal initial seed P E block H hH S hcover
    x hx p v ha hv hmass
    (fullNetwork_small_of_budget terminal initial seed P E block H hH S hcover
      x p u v γ ha hu hv hγ hD) a hreach

/-- An actual finite horizontal component through every reachable master. -/
theorem cycle_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ)
    (a : Data) (ha : a ∈ vertices E (outer H) (masters terminal) S)
    (hreach : (N).Reachable p a) :
    ∃ C : FiniteHorizontalCycles.Cycle HM ((N).Reachable p) a,
      C.length ≤ S.card ∧ ∀ i, x p/2 < x (C.vertex i) := by
  have hp := payload_pos_of_budget terminal initial seed P E block H hH S hcover
    x p u γ (hx p) hD
  have hv : 0 < v := hp.trans_le
    ((Finset.single_le_sum (fun a _ => hx a) (Finset.mem_univ p)).trans hmass)
  obtain ⟨C,hC⟩ := horizontal_cycle_of_small_energy terminal initial seed P E block H hH S hcover
    x hx p v hp hv hmass
    (fullNetwork_small_of_budget terminal initial seed P E block H hH S hcover
      x p u v γ hp hu hv hγ hD) a ha hreach
  exact ⟨C,cycle_length_le_support terminal initial seed P E block H hH S hcover C,hC⟩

/-- A reachable master has its real horizontal port, with quarter mass. -/
theorem horizontal_port_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ)
    (a : Data) (ha : a ∈ vertices E (outer H) (masters terminal) S)
    (hreach : (N).Reachable p a) :
    ∃ h ∈ S, UnitJ E block (outer H) (schema terminal initial) a h ∧ x p/4 < x h := by
  have hp := payload_pos_of_budget terminal initial seed P E block H hH S hcover
    x p u γ (hx p) hD
  have haheavy := (reachable_of_budget terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD a hreach).2
  have hmod := moduleDefect_le_total terminal initial seed P E block H hH S hcover x 0
  change (JC).defect x x ≤ D x at hmod
  have hquad := totalDefect_lt_quadratic terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD
  have hsmall : (JC).defect x x < (x p)^2/16 := by nlinarith [sq_nonneg (x p)]
  obtain ⟨h,hh,hheavy⟩ := MatchingPortBounds.partner_of_small_defect JC x x a ha
    (x p) hp haheavy hsmall
  obtain ⟨_,hhS,hj⟩ := (mem_jcMatching terminal initial seed P E block H hH S hcover a h).mp hh
  exact ⟨h,hhS,hj,hheavy⟩

/-- The output port is required exactly at nonterminal masters. Its
quarter-mass estimate uses the actual Kc matching and its missing squares. -/
theorem output_port_of_budget (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a)
    (p : Data) (u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ) (hD : D x < u*(x p)^3/γ)
    (a : Data) (ha : a ∈ vertices E (outer H) (nonterminalMasters terminal) S)
    (hreach : (N).Reachable p a) :
    ∃ b ∈ S, UnitK E block (outer H) (schema terminal initial) a b ∧ x p/4 < x b := by
  have hp := payload_pos_of_budget terminal initial seed P E block H hH S hcover
    x p u γ (hx p) hD
  have haheavy := (reachable_of_budget terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD a hreach).2
  have hmod := moduleDefect_le_total terminal initial seed P E block H hH S hcover x 2
  change (KC).defect x x ≤ D x at hmod
  have hquad := totalDefect_lt_quadratic terminal initial seed P E block H hH S hcover
    x hx p u v γ hu hmass hγ hD
  have hsmall : (KC).defect x x < (x p)^2/16 := by nlinarith [sq_nonneg (x p)]
  obtain ⟨b,hb,hheavy⟩ := MatchingPortBounds.partner_of_small_defect KC x x a ha
    (x p) hp haheavy hsmall
  obtain ⟨_,hbS,hk⟩ := (mem_kcMatching terminal initial seed P E block H hH S hcover a b).mp hb
  exact ⟨b,hbS,hk,hheavy⟩

end TuranUniversality.StructuralThree.StructuralBudgetCompletion
