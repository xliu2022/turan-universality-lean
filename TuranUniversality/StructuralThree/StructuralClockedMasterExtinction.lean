module

public import TuranUniversality.StructuralThree.StructuralClockedPast

/-!
# Uniform extinction of actual master atoms in the nonhalting case

For a prescribed positive mass, the defect threshold depends only on that
mass and the fixed finite product alphabet.  It is independent of the
size of the original finite graph.  A heavy master gives a bounded-width
actual row, enough genuine predecessors, and a forbidden repeated actual
machine row on a path to terminal.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedMasterExtinction

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder StructuralHorizontalEnergy StructuralClockedMachineSemantics
  FiniteHorizontalCycles StructuralPhysicalDefect StructuralClockedRows

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Fintype Γ] [Fintype Λ]

noncomputable def threshold (ε : ℝ) (widthBound : ℕ) : ℝ :=
  (ε / (3 : ℝ)^(Fintype.card (ClockedLocalSystem.State Γ Λ)^widthBound))^3 / 256

theorem threshold_pos (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) :
    0 < threshold (Γ := Γ) (Λ := Λ) ε widthBound := by
  unfold threshold
  positivity

variable [Inhabited Γ] [Inhabited Λ] [DecidableEq Γ] [DecidableEq Λ]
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

/-- The same explicit alphabet-only threshold works for every finite
actual carrier and every covered support. -/
theorem master_lt (hhalt : ¬(TM0.eval M input).Dom)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0) (ε : ℝ) (hε : 0 < ε)
    (widthBound : ℕ) (hwidth : 2 / ε ≤ (widthBound : ℝ))
    (hD : D x < threshold (Γ := Γ) (Λ := Λ) ε widthBound)
    (a : Data) (ha : a ∈ DecodedMatchingExtraction.vertices E (outer H) (masters term) S) :
    x a < ε := by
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
  obtain ⟨states, h0, hsteps⟩ := StructuralClockedPast.backward_chain M input P E block H hH S hcover
    hhalt x hx hmass N n C hlen hxa hsmall hp hz
  have hcard := ClockedLocalSystem.backward_chain_card_bound M states hsteps
    (by rw [h0]; exact hp) hz
  have hstate : 1 ≤ Fintype.card (ClockedLocalSystem.State Γ Λ) := by
    exact Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr
      ⟨⟨.initial, .leftWall, ⟨.pre, .pre, .pre, .L⟩⟩⟩)
  have hcardle : Fintype.card (ClockedLocalSystem.CyclicRow n Γ Λ) ≤ N := by
    simp only [ClockedLocalSystem.CyclicRow, Fintype.card_fun, Fintype.card_fin]
    exact pow_le_pow_right' hstate (hlen ▸ hlenBound)
  exact (not_lt_of_ge hcardle) hcard

end TuranUniversality.StructuralThree.StructuralClockedMasterExtinction
