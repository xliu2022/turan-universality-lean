module

public import TuranUniversality.StructuralThree.StructuralClockedMasterExtinction
public import TuranUniversality.StructuralThree.StructuralIndexedTransfer

/-! # Uniform extinction of every actual nonneutral physical atom -/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralClockedIndexedExtinction

open scoped BigOperators
open Turing TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralClockedMachineSemantics StructuralPhysicalDefect

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

universe u v w z
variable {Γ : Type u} {Λ : Type v} [Fintype Γ] [Fintype Λ]

noncomputable def threshold (ε : ℝ) (widthBound : ℕ) : ℝ :=
  min (StructuralClockedMasterExtinction.threshold (Γ := Γ) (Λ := Λ) (ε / 16) widthBound)
    (ε^2 / 512)

theorem threshold_pos (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) :
    0 < threshold (Γ := Γ) (Λ := Λ) ε widthBound := by
  apply lt_min
  · exact StructuralClockedMasterExtinction.threshold_pos _ (by positivity) _
  · positivity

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

/-- No finite-carrier cardinality occurs in this extinction threshold.
The declaration and weight refer to the actual original graph vertex. -/
theorem indexed_lt (hhalt : ¬(TM0.eval M input).Dom)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0) (ε : ℝ) (hε : 0 < ε)
    (widthBound : ℕ) (hwidth : 32 / ε ≤ (widthBound : ℝ))
    (hD : D x < threshold (Γ := Γ) (Λ := Λ) ε widthBound)
    (a : Data) (ha : a ∈ S) (k : Kind (ClockedLocalSystem.State Γ Λ) term)
    (hdecl : GuardedRootCode.candidates E (outer H) a = {k}) (hk : k ≠ neutral term) : x a < ε := by
  by_contra hn
  obtain ⟨b, hb, hxb⟩ := StructuralIndexedTransfer.master_of_indexed term init seed P E block H hL S hcover
    x ε hε (hD.trans_le (min_le_right _ _)) a ha k hdecl hk (le_of_not_gt hn)
  have hw : 2 / (ε / 16) ≤ (widthBound : ℝ) := by
    convert hwidth using 1
    ring
  have hsmall := StructuralClockedMasterExtinction.master_lt M input P E block H hH S hcover hhalt
    x hx hmass hsupport (ε / 16) (by positivity) widthBound hw
    (hD.trans_le (min_le_left _ _)) b hb
  exact (not_lt_of_ge hsmall.le) hxb

include hH in
/-- The sum of squared actual indexed coordinates is bounded by the
same prescribed atom bound.  This is suitable for finite-law averaging. -/
theorem indexed_square_le (hhalt : ¬(TM0.eval M input).Dom)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
    (hsupport : ∀ a, a ∉ S → x a = 0) (ε : ℝ) (hε : 0 < ε)
    (widthBound : ℕ) (hwidth : 32 / ε ≤ (widthBound : ℝ))
    (hD : D x < threshold (Γ := Γ) (Λ := Λ) ε widthBound)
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
      have hsmall := indexed_lt M input P E block H hH S hcover hhalt x hx hmass hsupport ε hε
        widthBound hwidth hD a (hIS ha) k hdecl hk
      nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (hx a)]
    _ = ε * (∑ a ∈ I, x a) := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hm hε.le
    _ = ε := mul_one _

end TuranUniversality.StructuralThree.StructuralClockedIndexedExtinction
