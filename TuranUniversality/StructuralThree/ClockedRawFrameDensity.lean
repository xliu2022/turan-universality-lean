module

public import TuranUniversality.StructuralThree.ClockedFrameCompletion
public import TuranUniversality.StructuralThree.ClockedRawMargins

@[expose] public section

/-! # Positive frame density at the unchanged original weighting

Actual terminal-law margins give positive original root weights and
singleton candidate masses. Legal root/code completion gives their exact
frame product. The original score deficit controls all lost frame copies.
The final theorem has no declaration, coverage or frame-density premise.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedRawFrameDensity

open scoped BigOperators
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedFrameCompletion

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

def frameFloor (p : Parameters) : ℝ :=
  (15/(32*(Fintype.card p.Roots:ℝ)))^(Fintype.card p.Roots) *
    (7/(64*(Fintype.card p.Roots:ℝ)))^3

theorem frameFloor_pos (p : Parameters) : 0 < frameFloor p := by
  have hq : (0:ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  unfold frameFloor
  positivity

def tolerance (p : Parameters) (F : ℝ) : ℝ :=
  min (ClockedRawMargins.tolerance p F) (frameFloor p / (2*(6*p.frame.edges.card+1)))

theorem tolerance_pos (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < tolerance p F := by
  apply lt_min (ClockedRawMargins.tolerance_pos p F hF)
  exact div_pos (frameFloor_pos p) (by positivity)

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
  (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)

include hF hbound hH hx in
theorem candidate_product_lower
    (hnear : F - ClockedRawMargins.tolerance p F ≤ H.edgePolynomial x) :
    frameFloor p ≤ candidateFrameProduct p H x := by
  have hm := ClockedRawMargins.margins_of_near p β F hF hbound H hH x hx hnear
  have hq : (0:ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have hr : (15/(32*(Fintype.card p.Roots:ℝ)))^(Fintype.card p.Roots) ≤
      ∏ r, x (.inl r) := by
    calc
      _ = ∏ _ : p.Roots, (15/(32*(Fintype.card p.Roots:ℝ))) := by
        simp only [Finset.prod_const,Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun r _ => (hm.1 r).le)
  have ht : (7/(64*(Fintype.card p.Roots:ℝ)))^3 ≤
      ∏ i : Fin 3, ActualCandidateMass.mass (codePairs p.scalar.codes) H
        (fun B => B = {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i})
        (fun d => x (.inr d)) := by
    calc
      _ = ∏ _ : Fin 3, (7/(64*(Fintype.card p.Roots:ℝ))) := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hm.2 _)
  exact mul_le_mul hr ht (by positivity) (Finset.prod_nonneg (fun r _ => hx.1 (.inl r)))

include hF hbound hH hx in
/-- An arbitrary legal rooted graph close to the common optimum has a
uniform positive density of actual frames at its original weights. -/
theorem density_lower_of_near
    (hnear : F - tolerance p F ≤ H.edgePolynomial x) :
    frameFloor p / 2 ≤ p.frame.weightedHomDensity H x := by
  have hnear' : F - ClockedRawMargins.tolerance p F ≤ H.edgePolynomial x :=
    (sub_le_sub_left (min_le_left _ _) F).trans hnear
  have hp := candidate_product_lower p β F hF hbound H hH x hx hnear'
  have hc := frame_density_deficit p F hF.le hbound H hH x hx
  have ht : tolerance p F ≤ frameFloor p / (2*(6*p.frame.edges.card+1)) := min_le_right _ _
  have hden : (0:ℝ) < 2*(6*p.frame.edges.card+1) := by positivity
  have he := (le_div_iff₀ hden).mp ht
  have hgap : F-H.edgePolynomial x ≤ tolerance p F := by linarith
  have hm := mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have htol := (tolerance_pos p F hF).le
  nlinarith

end TuranUniversality.StructuralThree.ClockedRawFrameDensity
