module

public import TuranUniversality.StructuralThree.StructuralClockedRows
public import TuranUniversality.StructuralThree.StructuralForwardRows
public import TuranUniversality.Computation.ClockedInitialTerminal

/-!
# Actual backward rows below a finite physical-defect threshold

Each predecessor is an actual time-matching predecessor in the original
graph, and every row word is its actual singleton declaration.  The
finite backward construction is incompatible with the concrete machine's
R1 once its length reaches the number of words of the fixed width.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedPast

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralClockedMachineSemantics StructuralMachineWindows CausalWindowGrammar
  FiniteHorizontalCycles StructuralClockedRows StructuralPhysicalDefect

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Inhabited Γ] [Inhabited Λ]
  [Fintype Γ] [Fintype Λ] [DecidableEq Γ] [DecidableEq Λ]
  (M : TM0.Machine Γ Λ) (input : List Γ)
  {Roots : Type w} [Fintype Roots] [DecidableEq Roots]
  {Data : Type z} [Fintype Data] [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind (ClockedLocalSystem.State Γ Λ) ClockedLocalSystem.terminal → Finset (Finset Roots))
  (block : Roots → Block) (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily ClockedLocalSystem.terminal
      ClockedLocalSystem.initial ClockedLocalSystem.seed P E block (tableRules M input)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)

local notation "term" => ClockedLocalSystem.terminal (Γ := Γ) (Λ := Λ)
local notation "init" => ClockedLocalSystem.initial (Γ := Γ) (Λ := Λ)
local notation "seed" => ClockedLocalSystem.seed (Γ := Γ) (Λ := Λ)
local notation "hC" => StructuralWindowCompiler.causal_avoidance term init seed P E block
  (tableRules M input) H hH
local notation "hL" => StructuralCausalRules.local_avoidance term init seed P E block H hC
local notation "HM" => typedHorizontal term init seed P E block H hL S hcover
local notation "VM" => typedVertical term init seed P E block H hL S hcover
local notation "D" => totalDefect term init seed P E block H hL S hcover
local notation "row" => cycleRow M input P E block H hH S hcover

omit [Fintype Data] in
theorem row_prefix {Reach : Data → Prop} {a : Data} (C : Cycle HM Reach a)
    (n : ℕ) (hlen : C.length = n + 1)
    (hinit : ClockedLocalSystem.rowPhase (row C n) = .initial) :
    ClockedLocalSystem.RowPrefix input (row C n) := by
  intro i hs j hj
  have ht := cycle_prefix M input P E block H hH S hcover C
    (CausalLocalSystem.inputSymbols input).length (ClockedLocalSystem.prefixTable input)
    (by simp [tableRules, machinePrefixRule]) i
  have hphase := (ClockedLocalSystem.row_phase_eq M
    (cycleRow_legal M input P E block H hH S hcover C n hlen)
    (ClockedLocalSystem.cycleIndex n i)).trans hinit
  rw [cycleRow_index M input P E block H hH S hcover C n hlen] at hphase hs
  have hp := (CausalLocalSystem.mem_prefixTable input _).mp
    ((ClockedLocalSystem.mem_prefixTable input _).mp ht)
    (by simp only [Fin.val_zero, Nat.add_zero, ClockedLocalSystem.project, hphase,
      ClockedLocalSystem.coarse])
    (by simpa only [Fin.val_zero, Nat.add_zero, ClockedLocalSystem.project] using hs) ⟨j, hj⟩
  rw [cycleRow_index M input P E block H hH S hcover C n hlen]
  simpa only [ClockedLocalSystem.project, Fin.val_castSucc, List.get_eq_getElem,
    List.getElem?_eq_getElem hj] using hp

omit [Fintype Data] in
theorem noninitial_of_nonhalting (hhalt : ¬(TM0.eval M input).Dom)
    {Reach : Data → Prop} {a : Data} (C : Cycle HM Reach a)
    (n : ℕ) (hlen : C.length = n + 1) {z : ClockedLocalSystem.CyclicRow n Γ Λ}
    (hp : Relation.ReflTransGen (ClockedLocalSystem.RowStep M) (row C n) z)
    (hz : ClockedLocalSystem.rowPhase z = .terminal) :
    masterFlag term E H init a = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  have hf := cycleRow_flag M input P E block H hH S hcover C n init
  rw [← hf] at hi
  have hphase : ClockedLocalSystem.rowPhase (row C n) = .initial := by
    simpa only [ClockedLocalSystem.initial, ClockedLocalSystem.rowPhase, beq_iff_eq] using hi
  exact hhalt (ClockedLocalSystem.initial_terminal_halts_and_seed M input hphase hp hz
    (row_prefix M input P E block H hH S hcover C n hlen hphase)).1

theorem terminal_path (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0) {a : Data} (C : Cycle HM (fun _ => True) a)
    (n : ℕ) (hlen : C.length = n + 1) (hxa : 0 < x a) (hD : D x < (x a)^3 / 256) :
    ∃ z : ClockedLocalSystem.CyclicRow n Γ Λ,
      Relation.ReflTransGen (ClockedLocalSystem.RowStep M) (row C n) z ∧
        ClockedLocalSystem.rowPhase z = .terminal := by
  have ha : a ∈ DecodedMatchingExtraction.vertices E (outer H) (masters term) S := by
    simpa only [C.start_eq] using C.mem 0
  obtain ⟨b, CY, hbt, _⟩ := StructuralForwardRows.terminal_array term init seed P E block H hC
    S hcover x hx hmass hsupport a ha hxa hD
  have hlen0 := C.length_eq_of_start_eq (CY.row 0) CY.first.symm
  have hwidth : CY.width = n + 1 := by rw [← CY.width_eq 0, ← hlen0, hlen]
  have hrows (t : Fin (CY.height + 1)) : (CY.row t).length = n + 1 :=
    (CY.width_eq t).trans hwidth
  let states : Fin (CY.height + 1) → ClockedLocalSystem.CyclicRow n Γ Λ := fun t => row (CY.row t) n
  have hstart : states 0 = row C n := by
    funext i
    apply cycleState_eq M input P E block H hH S hcover
    exact (CY.row 0).vertex_eq_of_start_eq C CY.first i.val
  have hsteps (t : Fin CY.height) : ClockedLocalSystem.RowStep M
      (states t.castSucc) (states t.succ) :=
    cycleRow_step M input P E block H hH S hcover _ _ n
      (hrows t.castSucc) (hrows t.succ) (CY.vertical t)
  refine ⟨states (Fin.last CY.height), ?_, ?_⟩
  · rw [← hstart]
    exact ClockedLocalSystem.row_chain_reachable M states hsteps 0 (Fin.last CY.height) (Fin.zero_le _)
  · have hf := cycleRow_flag M input P E block H hH S hcover (CY.row (Fin.last CY.height)) n term
    have ht := (congrArg (masterFlag term E H term) CY.last).trans hbt
    simpa only [states, ClockedLocalSystem.terminal, ClockedLocalSystem.rowPhase, beq_iff_eq] using hf.trans ht

theorem backward_chain (hhalt : ¬(TM0.eval M input).Dom)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (k n : ℕ) {a : Data} (C : Cycle HM (fun _ => True) a)
    (hlen : C.length = n + 1) (hxa : 0 < x a)
    (hD : D x < (x a / (3 : ℝ)^k)^3 / 256)
    {z : ClockedLocalSystem.CyclicRow n Γ Λ}
    (hp : Relation.ReflTransGen (ClockedLocalSystem.RowStep M) (row C n) z)
    (hz : ClockedLocalSystem.rowPhase z = .terminal) :
    ∃ states : Fin (k + 1) → ClockedLocalSystem.CyclicRow n Γ Λ,
      states 0 = row C n ∧
        ∀ i : Fin k, ClockedLocalSystem.RowStep M (states i.succ) (states i.castSucc) := by
  induction k generalizing a with
  | zero => exact ⟨fun _ => row C n, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hpow : 1 ≤ (3 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hdiv : x a / (3 : ℝ)^(k + 1) ≤ x a / 3 := by
      apply div_le_div_of_nonneg_left hxa.le (by norm_num)
      rw [pow_succ]
      nlinarith
    have hsmall : D x < (x a / 3)^3 / 256 := hD.trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv 3) (by norm_num))
    have hsource : D x < (x a)^3 / 256 := hsmall.trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith : x a / 3 ≤ x a) 3)
        (by norm_num))
    have ha : a ∈ DecodedMatchingExtraction.vertices E (outer H) (masters term) S := by
      simpa only [C.start_eq] using C.mem 0
    obtain ⟨b, hba, hb, hxb⟩ := StructuralRowEnergy.predecessor_of_small_defect term init seed
      P E block H hC S hcover x hx hmass a ha hxa hsource
      (noninitial_of_nonhalting M input P E block H hH S hcover hhalt C n hlen hp hz)
    have hbpos : 0 < x b := lt_trans (by positivity) hxb
    have hbsmall : D x < (x b)^3 / 256 := hsmall.trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxb.le 3) (by norm_num))
    obtain ⟨Q, _⟩ := StructuralRowEnergy.cycle_of_small_defect term init seed P E block H hC S hcover
      x hx hmass b hb hbpos hbsmall
    obtain ⟨heq, hv⟩ := StructuralRowEnergy.transport_of_small_defect term init seed P E block H hC
      S hcover x hx hmass Q C hbpos hbsmall hba
    have hQ : Q.length = n + 1 := heq.trans hlen
    have hstep := cycleRow_step M input P E block H hH S hcover Q C n hQ hlen hv
    have hquot : x a / (3 : ℝ)^(k + 1) < x b / (3 : ℝ)^k := by
      calc
        x a / (3 : ℝ)^(k + 1) = (x a / 3) / (3 : ℝ)^k := by rw [pow_succ]; ring
        _ < _ := div_lt_div_of_pos_right hxb (by positivity)
    have hind : D x < (x b / (3 : ℝ)^k)^3 / 256 := hD.trans_le
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hquot.le 3) (by norm_num))
    obtain ⟨states, h0, hsteps⟩ := ih Q hQ hbpos hind (hp.head hstep)
    refine ⟨Fin.cons (row C n) states, rfl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0] using hstep
    · change ClockedLocalSystem.RowStep M (states j.succ) (states j.castSucc)
      exact hsteps j

end TuranUniversality.StructuralThree.StructuralClockedPast
