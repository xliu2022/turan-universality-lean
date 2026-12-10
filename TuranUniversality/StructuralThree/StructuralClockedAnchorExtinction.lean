module

public import TuranUniversality.StructuralThree.StructuralClockedAnchorPast
public import TuranUniversality.StructuralThree.StructuralClockedIndexedExtinction

/-!
# Uniform exterior extinction after the actual anchor is zeroed

No nonhalting premise is used.  The unique-anchor law is the actual local
phase rule read from the original graph.  Once the coordinate of an
existing payload-J anchor is zero, a uniformly small physical defect
forces every remaining indexed coordinate to be small.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedAnchorExtinction

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralHorizontalEnergy StructuralClockedMachineSemantics
  FiniteHorizontalCycles StructuralPhysicalDefect StructuralClockedRows StructuralLocalCompiler
  StructuralClockedAnchorPast

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Fintype Γ] [Fintype Λ]
  [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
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
local notation "D" => totalDefect term init seed P E block H hL S hcover
local notation "PS" => phaseSystem term init seed P E block H hL S hcover

omit [Fintype Data] in
/-- The actual single-anchor grammar discharges every other zero-anchor
obligation from just the chosen real payload-J edge and its zero weight. -/
theorem anchorZero_of_chosen (x : Data → ℝ) {p b : Data} (hp : p ∈ (PS).payload)
    (hj : (p, b) ∈ (PS).J.pairs) (hx : x p = 0) :
    AnchorZero M input P E block H hH S hcover x := by
  intro q c hq hqc
  have heq := (PS).anchor p q b c hp hq hj hqc
  rwa [← heq]

theorem master_lt (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0)
    (hanchor : AnchorZero M input P E block H hH S hcover x)
    (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) (hwidth : 2 / ε ≤ (widthBound : ℝ))
    (hD : D x < StructuralClockedMasterExtinction.threshold (Γ := Γ) (Λ := Λ) ε widthBound)
    (a : Data) (ha : a ∈ DecodedMatchingExtraction.vertices E (outer H) (masters term) S) : x a < ε := by
  by_contra hn
  have hεa : ε ≤ x a := le_of_not_gt hn
  have hxa := hε.trans_le hεa
  let N := Fintype.card (ClockedLocalSystem.State Γ Λ)^widthBound
  have hpow : 1 ≤ (3 : ℝ)^N := one_le_pow₀ (by norm_num)
  have hsmall : D x < (x a / (3 : ℝ)^N)^3 / 256 := hD.trans_le
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hεa (by positivity)) 3) (by norm_num))
  have hbase : D x < (x a)^3 / 256 := hsmall.trans_le
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_self hxa.le hpow) 3) (by norm_num))
  obtain ⟨C, hheavy⟩ := StructuralRowEnergy.cycle_of_small_defect term init seed P E block H hC S hcover
    x hx hmass a ha hxa hbase
  have hmassC := (C.mass_bound x hx (x a / 2) (fun i => (hheavy i).le)).trans hmass
  have hlenReal : (C.length : ℝ) ≤ 2 / ε := by
    apply (le_div_iff₀ hε).mpr
    have hc : (0 : ℝ) ≤ C.length := Nat.cast_nonneg _
    nlinarith
  have hlenBound : C.length ≤ widthBound := by exact_mod_cast hlenReal.trans hwidth
  let n := C.length - 1
  have hlen : C.length = n + 1 := by have := C.positive; dsimp only [n]; omega
  obtain ⟨z, hp, hz⟩ := StructuralClockedPast.terminal_path M input P E block H hH S hcover
    x hx hmass hsupport C n hlen hxa hbase
  obtain ⟨states, h0, hsteps⟩ := StructuralClockedAnchorPast.backward_chain M input P E block H hH S hcover
    x hx hmass hanchor N n C hlen hxa hsmall hp hz
  have hcard := ClockedLocalSystem.backward_chain_card_bound M states hsteps
    (by rw [h0]; exact hp) hz
  have hstate : 1 ≤ Fintype.card (ClockedLocalSystem.State Γ Λ) := by
    exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr
      ⟨⟨.initial, .leftWall, ⟨.pre, .pre, .pre, .L⟩⟩⟩)
  have hcardle : Fintype.card (ClockedLocalSystem.CyclicRow n Γ Λ) ≤ N := by
    simp only [ClockedLocalSystem.CyclicRow, Fintype.card_fun, Fintype.card_fin]
    exact pow_le_pow_right' hstate (hlen ▸ hlenBound)
  exact (not_lt_of_ge hcardle) hcard

theorem indexed_lt (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0)
    (hanchor : AnchorZero M input P E block H hH S hcover x)
    (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) (hwidth : 32 / ε ≤ (widthBound : ℝ))
    (hD : D x < StructuralClockedIndexedExtinction.threshold (Γ := Γ) (Λ := Λ) ε widthBound)
    (a : Data) (ha : a ∈ S) (k : Kind (ClockedLocalSystem.State Γ Λ) term)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {k}) (hk : k ≠ neutral term) : x a < ε := by
  by_contra hn
  obtain ⟨b, hb, hxb⟩ := StructuralIndexedTransfer.master_of_indexed term init seed P E block H hL S hcover
    x ε hε (hD.trans_le (min_le_right _ _)) a ha k hdecl hk (le_of_not_gt hn)
  have hw : 2 / (ε / 16) ≤ (widthBound : ℝ) := by
    convert hwidth using 1
    ring
  have hsmall := master_lt M input P E block H hH S hcover x hx hmass hsupport hanchor
    (ε / 16) (by positivity) widthBound hw (hD.trans_le (min_le_left _ _)) b hb
  exact (not_lt_of_ge hsmall.le) hxb

/-- Every actual exterior indexed square is controlled in aggregate,
with the weights and declarations still belonging to the original host. -/
theorem indexed_square_le (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0)
    (hanchor : AnchorZero M input P E block H hH S hcover x)
    (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) (hwidth : 32 / ε ≤ (widthBound : ℝ))
    (hD : D x < StructuralClockedIndexedExtinction.threshold (Γ := Γ) (Λ := Λ) ε widthBound)
    (I : Finset Data) (hIS : I ⊆ S)
    (hI : ∀ a ∈ I, ∃ k : Kind (ClockedLocalSystem.State Γ Λ) term,
      GuardedRootCode.candidates E (outer H) a = {k} ∧ k ≠ neutral term) :
    ∑ a ∈ I, (x a)^2 ≤ ε := by
  have hm : (∑ a ∈ I, x a) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hx a)).trans hmass
  calc
    (∑ a ∈ I, (x a)^2) ≤ ∑ a ∈ I, ε * x a := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨k, hdecl, hk⟩ := hI a ha
      have hsmall := indexed_lt M input P E block H hH S hcover x hx hmass hsupport hanchor ε hε
        widthBound hwidth hD a (hIS ha) k hdecl hk
      nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (hx a)]
    _ = ε * (∑ a ∈ I, x a) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hm hε.le
    _ = ε := mul_one _

end TuranUniversality.StructuralThree.StructuralClockedAnchorExtinction
