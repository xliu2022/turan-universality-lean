module

public import TuranUniversality.StructuralThree.ClockedSampleArrayInvariants
public import TuranUniversality.StructuralThree.ClockedSamplingEvents

@[expose] public section

/-! # A genuine good reference with a carrier-independent array error factor -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedGoodReferenceSelection

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples ClassRepresentativeSampling IndependentVectorSampling
  ClockedSampledHeavyClasses ClockedSampleArrayInvariants FiniteArrayApproximation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000

theorem exists_leaf_good {Ω : Type*} (L : FiniteLaw Ω) (P : Ω → Prop)
    (h : FiniteCoupling.failure L P < 1) : ∃ ω,L.Leaf ω ∧ P ω := by
  obtain ⟨ω,hω,hP,_⟩ := FiniteCoupling.exists_good_same_value L (fun _ => ()) P () (by
    simpa only [FiniteCoupling.mismatch,ite_true,FiniteLaw.expect_const,zero_add] using h)
  exact ⟨ω,hω,hP⟩

variable (p : Parameters) {β : BinaryWord} (A : History p β)

def factor : ℝ := 2 * (Fintype.card (Core A) + 1 : ℕ) +
  21 * ((Fintype.card (Core A) + 1 : ℕ) : ℝ)^2

theorem factor_nonneg : 0 ≤ factor p A := by unfold factor; positivity

universe u v
variable {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label)
  (S : Finset (Option Label)) (N : ℕ) (t : ℝ)
  (hx : ProbabilityWeights x) (a₀ : Data) (δ : ℝ)

local notation "L" => distribution p H x c S N hx a₀
local notation "P" => ClockedSamplingEvents.Good p β H x c S N a₀ δ
local notation "Macro" => {j : Option Label // j ∈ macroClasses p H x c S t}

def value (ω : Slot S N → Data) :=
  arrayValue (ClockedArrayReadback.packetType p H) (ClockedArrayReadback.array p H)
    (sampleArray p H x c S N t ω)

theorem exists_reference (ε : ℝ)
    (hfailure : FiniteCoupling.failure L P ≤ ε)
    (hsmall : (factor p A + 1)*ε < 1)
    (hinv : ∀ ω,P ω → Invariants p β A H x c S N t ω)
    (hcard : ∀ ω,P ω → (macroClasses p H x c S t).card = Fintype.card (Core A)+1) :
    ∃ ω,(L).Leaf ω ∧ P ω ∧
      FiniteCoupling.mismatch L (value p H x c S N t) (value p H x c S N t ω) ≤ factor p A*ε := by
  have hfac := factor_nonneg p A
  have he : 0 ≤ ε := (FiniteCoupling.failure_nonneg L P).trans hfailure
  have he1 : ε < 1 := by nlinarith
  obtain ⟨ω₁,_,hω₁⟩ := exists_leaf_good L P (hfailure.trans_lt he1)
  have hcard' : Fintype.card Macro = Fintype.card (Core A)+1 := by
    simpa only [Fintype.card_coe] using hcard ω₁ hω₁
  have hf : IndependentArraySelection.factor (I := Macro) (Relation := Fin 7) = factor p A := by
    simp only [IndependentArraySelection.factor,factor,hcard',Fintype.card_fin]
    norm_num
  let μ := slotProbability (vectors p H x c S N) a₀
  let hμ := slotProbability_probability (vectors p H x c S N)
    (vectors_nonneg p H x c S N hx) a₀
  obtain ⟨ω,hω,hP,hm⟩ := IndependentArraySelection.exists_good_reference μ hμ
    (macroSlot p H x c S N t) (ClockedSampleArrayInvariants.macroSlot_injective p H x c S N t)
    (ClockedArrayReadback.packetType p H) (fun k => (ClockedFiniteArray.kindCount p A k : ℝ))
    (ClockedArrayReadback.array p H) (degree p H x c S t)
    (ClockedArrayReadback.array_symm p H) P (fun ω _ hω => hinv ω hω) (by
      rw [hf]
      exact (mul_le_mul_of_nonneg_left hfailure (by linarith)).trans_lt hsmall)
  refine ⟨ω,hω,hP,?_⟩
  rw [hf] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hfailure hfac)

end TuranUniversality.StructuralThree.ClockedGoodReferenceSelection
