module

public import TuranUniversality.StructuralThree.StructuralClockedPast
public import TuranUniversality.StructuralThree.StructuralIndexedTransfer

/-!
# Actual backward rows after zeroing the unique payload anchor

This is independent of whether the machine halts.  An actual initial row
on a path to terminal contains an actual eligible seed.  The physical
forward gate gives its real payload--seed attachment and a positive
payload-J anchor.  Hence such a row is impossible when every actual
payload-J anchor has zero weight.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedAnchorPast

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralHorizontalEnergy StructuralTimeExtraction
  StructuralClockedMachineSemantics StructuralMachineWindows CausalWindowGrammar
  FiniteHorizontalCycles StructuralClockedRows StructuralPhysicalDefect
  StructuralLocalCompiler StructuralEffectiveCompletion DecodedMatchingExtraction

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
local notation "D" => totalDefect term init seed P E block H hL S hcover
local notation "N" => StructuralTimeEnergy.fullNetwork term init seed P E block H hL S hcover
local notation "PS" => phaseSystem term init seed P E block H hL S hcover
local notation "row" => cycleRow M input P E block H hH S hcover

/-- Only original weights at actual J-anchored payload vertices occur in
this condition.  It makes no assertion about hypothetical histories. -/
def AnchorZero (x : Data → ℝ) : Prop :=
  ∀ p b, p ∈ (PS).payload → (p, b) ∈ (PS).J.pairs → x p = 0

theorem noninitial (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hanchor : AnchorZero M input P E block H hH S hcover x)
    {Reach : Data → Prop} {a : Data} (C : Cycle HM Reach a)
    (n : ℕ) (hlen : C.length = n + 1) (hxa : 0 < x a) (hD : D x < (x a)^3 / 256)
    {z : ClockedLocalSystem.CyclicRow n Γ Λ}
    (hp : Relation.ReflTransGen (ClockedLocalSystem.RowStep M) (row C n) z)
    (hz : ClockedLocalSystem.rowPhase z = .terminal) :
    masterFlag term E H init a = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  have hf := cycleRow_flag M input P E block H hH S hcover C n init
  rw [← hf] at hi
  have hphase : ClockedLocalSystem.rowPhase (row C n) = .initial := by
    simpa only [ClockedLocalSystem.initial, ClockedLocalSystem.rowPhase, beq_iff_eq] using hi
  obtain ⟨j, hj⟩ := (ClockedLocalSystem.initial_terminal_halts_and_seed M input hphase hp hz
    (StructuralClockedPast.row_prefix M input P E block H hH S hcover C n hlen hphase)).2
  let c := C.vertex j.val
  let s := cycleState M input P E block H hH S hcover C j.val
  have hdecl : GuardedRootCode.candidates E (outer H) c = {master term s} :=
    cycleState_declared M input P E block H hH S hcover C j.val
  have hsi : init s = true := by
    have hh := (ClockedLocalSystem.row_phase_eq M
      (cycleRow_legal M input P E block H hH S hcover C n hlen) j).trans hphase
    simpa only [s, cycleRow, ClockedLocalSystem.initial, beq_iff_eq] using hh
  have hss : seed s = true := hj
  have hcS : c ∈ S := vertices_subset E (outer H) (masters term) S (C.mem j.val)
  have hcX : c ∈ (PS).X :=
    (mem_vertices E (outer H)
      (StructuralPhaseRules.leftTypes (payload term) (seeds term init seed)) S c).mpr
      ⟨hcS, master term s,
        (StructuralPhaseRules.mem_leftTypes _ _ _).mpr
          (Or.inr ((master_mem_seeds term init seed s).mpr ⟨hsi, hss⟩)), hdecl⟩
  have hcp : c ∉ (PS).payload := by
    intro hc
    have hpdecl := ((mem_phase_payload term init seed P E block H hL S hcover c).mp hc).2
    have heq := Finset.singleton_inj.mp (hdecl.symm.trans hpdecl)
    cases heq
  have hcseed : c ∈ (PS).seeds := Finset.mem_sdiff.mpr ⟨hcX, hcp⟩
  have henergy : (N).energy x < (x a)^3 / (8 * 1) := by
    simpa only [mul_one] using StructuralRowEnergy.network_small term init seed P E block H hC S hcover x a hxa hD
  have hreach : (N).Reachable a c := StructuralRowEnergy.cycle_reachable term init seed P E block H hC S hcover C j.val
  have hcomplete := (reachable_completion term init seed P E block H hL S hcover
    x hx a 1 hxa (by norm_num) hmass henergy c hreach).1
  obtain ⟨p, hpc⟩ := hcomplete.attachment_target hcseed
  have hreachp := hreach.tail (attachment_step_reverse term init seed P E block H hL S hcover hpc)
  have hweight := (reachable_completion term init seed P E block H hL S hcover
    x hx a 1 hxa (by norm_num) hmass henergy p hreachp).2
  obtain ⟨hpp, _, b, hjp, _⟩ := (PhaseAttachment.mem_attachment PS p c).mp hpc
  have hzero := hanchor p b hpp hjp
  linarith

theorem backward_chain (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hanchor : AnchorZero M input P E block H hH S hcover x)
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
    have ha : a ∈ vertices E (outer H) (masters term) S := by simpa only [C.start_eq] using C.mem 0
    obtain ⟨b, hba, hb, hxb⟩ := StructuralRowEnergy.predecessor_of_small_defect term init seed
      P E block H hC S hcover x hx hmass a ha hxa hsource
      (noninitial M input P E block H hH S hcover x hx hmass hanchor C n hlen hxa hsource hp hz)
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

end TuranUniversality.StructuralThree.StructuralClockedAnchorPast
