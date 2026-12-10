module

public import TuranUniversality.StructuralThree.FiniteIndependentMarginals
public import TuranUniversality.StructuralThree.FiniteArrayApproximation
public import TuranUniversality.StructuralThree.FiniteGoodEvents

@[expose] public section

/-! # A coherent actual full sample from finite-array rigidity

The fixed macroscopic slots inherit their genuine independent marginal
law. A good reference is then lifted back to an actual leaf of the full
sampler. Independence is never asserted after conditioning on goodness.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.IndependentArraySelection

open scoped BigOperators Classical
open FiniteArrayRigidity FiniteArrayComparisons FiniteArrayApproximation FiniteProductArrayLaw
  FiniteCoupling FiniteIndependentMarginals

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {I J V Kind Relation : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq Kind] [Fintype Relation]

def lift (v : I → V) : Configuration I V Unit := (v,fun _ => ())

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V]
  [DecidableEq Kind] [Fintype Relation] in
theorem lift_fst (c : Configuration I V Unit) : lift c.1 = c := by
  apply Prod.ext rfl
  exact Subsingleton.elim _ _

def factor : ℝ := 2 * Fintype.card I + 3 * Fintype.card Relation * (Fintype.card I : ℝ)^2

variable (μ : J → V → ℝ) (hμ : ∀ j,ProbabilityWeights (μ j)) (i : I → J)

def marginalLaw : FiniteLaw (Configuration I V Unit) :=
  FiniteProductArrayLaw.law (fun a => μ (i a)) unitPairWeights
    (fun a => hμ (i a)) unitPair_probability

omit [DecidableEq Kind] [Fintype Relation] in
theorem expect_restrict (hi : Function.Injective i) (f : Configuration I V Unit → ℝ) :
    (marginalLaw μ hμ i).expect f =
      (FiniteIndependentSamples.law μ hμ).expect (fun ω => f (lift (ω ∘ i))) := by
  calc
    _ = (marginalLaw μ hμ i).expect (fun c => f (lift c.1)) := by
      apply FiniteLaw.expect_congr
      exact (marginalLaw μ hμ i).all_of_forall fun c => congrArg f (lift_fst c).symm
    _ = (FiniteIndependentSamples.law (fun a => μ (i a)) (fun a => hμ (i a))).expect
        (fun v => f (lift v)) := by
      simpa only [marginalLaw] using expect_unit_array (fun a => μ (i a))
        (fun a => hμ (i a)) (fun v => f (lift v))
    _ = _ := (FiniteIndependentMarginals.expect_restrict μ hμ i hi _).symm

omit [DecidableEq Kind] [Fintype Relation] in
theorem failure_le (hi : Function.Injective i) (P : (J → V) → Prop)
    (Q : Configuration I V Unit → Prop)
    (h : ∀ ω,(FiniteIndependentSamples.law μ hμ).Leaf ω → P ω → Q (lift (ω ∘ i))) :
    failure (marginalLaw μ hμ i) Q ≤ failure (FiniteIndependentSamples.law μ hμ) P := by
  unfold FiniteCoupling.failure
  rw [expect_restrict μ hμ i hi]
  exact FiniteGoodEvents.failure_mono (FiniteIndependentSamples.law μ hμ) P _
    ((FiniteLaw.all_iff_forall_leaf _ _).mpr h)

/-- The reference is a full good sample, with one jointly consistent
assignment of every macroscopic type and relation bit. -/
theorem exists_good_reference (hi : Function.Injective i)
    (type : I → V → Kind) (y : Kind → ℝ)
    (R : Relation → I → I → V → V → Unit → ℝ)
    (degree : Relation → I → V → ℝ)
    (hsymm : ∀ e a b v w u,R e a b v w u = R e b a w v u)
    (P : (J → V) → Prop)
    (hcert : ∀ ω,(FiniteIndependentSamples.law μ hμ).Leaf ω → P ω →
      TotalGood (fun _ => 1) type y (lift (ω ∘ i)) ∧ DegreeGood R degree (lift (ω ∘ i)))
    (hsmall : (factor (I := I) (Relation := Relation)+1) *
      failure (FiniteIndependentSamples.law μ hμ) P < 1) :
    ∃ ω,(FiniteIndependentSamples.law μ hμ).Leaf ω ∧ P ω ∧
      mismatch (FiniteIndependentSamples.law μ hμ)
        (fun v => arrayValue type R (lift (v ∘ i))) (arrayValue type R (lift (ω ∘ i))) ≤
      factor (I := I) (Relation := Relation) * failure (FiniteIndependentSamples.law μ hμ) P := by
  let L := FiniteIndependentSamples.law μ hμ
  let Q : Configuration I V Unit → Prop := fun c => ∃ ω,L.Leaf ω ∧ P ω ∧ lift (ω ∘ i) = c
  let b := failure L P
  have hQ : failure (marginalLaw μ hμ i) Q ≤ b :=
    failure_le μ hμ i hi P Q (fun ω hω hp => ⟨ω,hω,hp,rfl⟩)
  have ht : failure (marginalLaw μ hμ i) (TotalGood (fun _ => 1) type y) ≤ b :=
    failure_le μ hμ i hi P _ (fun ω hω hp => (hcert ω hω hp).1)
  have hd : failure (marginalLaw μ hμ i) (DegreeGood R degree) ≤ b :=
    failure_le μ hμ i hi P _ (fun ω hω hp => (hcert ω hω hp).2)
  have he : errorBound (fun a => μ (i a)) unitPairWeights (fun a => hμ (i a))
      unitPair_probability (fun _ => 1) type y R degree ≤ factor (I := I) (Relation := Relation) * b := by
    have ht' := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2 * Fintype.card I)
    have hd' := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤
      3 * Fintype.card Relation * (Fintype.card I : ℝ)^2)
    unfold errorBound factor
    change _ ≤ (2 * Fintype.card I + 3 * Fintype.card Relation * (Fintype.card I : ℝ)^2) * b
    dsimp only [marginalLaw] at ht' hd'
    linarith
  have hsmall' : errorBound (fun a => μ (i a)) unitPairWeights (fun a => hμ (i a))
      unitPair_probability (fun _ => 1) type y R degree + failure (marginalLaw μ hμ i) Q < 1 := by
    change (factor (I := I) (Relation := Relation)+1) * b < 1 at hsmall
    linarith
  obtain ⟨c,_,hc,hm⟩ := array_good_reference (fun a => μ (i a)) unitPairWeights
    (fun a => hμ (i a)) unitPair_probability (fun _ => 1) (fun _ => by norm_num)
    type y R degree hsymm Q hsmall'
  obtain ⟨ω,hω,hp,hval⟩ := hc
  refine ⟨ω,hω,hp,?_⟩
  have hmarg := expect_restrict μ hμ i hi
    (fun d => @ite ℝ (arrayValue type R d = arrayValue type R c)
      (Classical.propDecidable _) 0 1)
  have hmarg' : mismatch (marginalLaw μ hμ i) (arrayValue type R) (arrayValue type R c) =
      mismatch L (fun v => arrayValue type R (lift (v ∘ i))) (arrayValue type R c) := by
    simpa only [FiniteCoupling.mismatch,L] using hmarg
  rw [hval]
  rw [← hmarg']
  exact hm.trans he

end TuranUniversality.StructuralThree.IndependentArraySelection
