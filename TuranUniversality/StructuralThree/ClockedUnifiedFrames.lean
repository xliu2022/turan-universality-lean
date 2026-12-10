module

public import TuranUniversality.StructuralThree.ClockedUnifiedRawMargins
public import TuranUniversality.StructuralThree.ClockedCanonicalFrames

@[expose] public section

/-! # Actual common frames at and above the macro optimum

The original-coordinate finite laws give a frame floor without a strict
gain assumption. The genuine root/code completion and original weighted
sampling therefore give common replacement frames also on the nonhalting
macro boundary. Every finite data carrier and weighting may vary.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace TuranUniversality.StructuralThree.ClockedUnifiedFrames

open Density TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedCanonicalPresentation ClockedCanonicalFrames ClockedFrameCompletion

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def frameFloor (p : Parameters) : ℝ :=
  (15/(16*(Fintype.card p.Roots : ℝ)))^(Fintype.card p.Roots)*
    (7/(32*(Fintype.card p.Roots : ℝ)))^3

theorem frameFloor_pos (p : Parameters) : 0 < frameFloor p := by
  have hq : (0:ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  unfold frameFloor
  positivity

def tolerance (p : Parameters) : ℝ :=
  min (ClockedUnifiedRawMargins.tolerance p) (frameFloor p/(2*(6*p.frame.edges.card+1)))

theorem tolerance_pos (p : Parameters) : 0 < tolerance p :=
  lt_min (ClockedUnifiedRawMargins.tolerance_pos p) (div_pos (frameFloor_pos p) (by positivity))

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hmacro hbound in
theorem candidate_product_lower {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F-ClockedUnifiedRawMargins.tolerance p ≤ H.edgePolynomial x) :
    frameFloor p ≤ candidateFrameProduct p H x := by
  have hm := ClockedUnifiedRawMargins.margins_of_near p H x β F hmacro hbound hH hx hnear
  have hq : (0:ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have hr : (15/(16*(Fintype.card p.Roots : ℝ)))^(Fintype.card p.Roots) ≤
      ∏ r,x (.inl r) := by
    calc
      _ = ∏ _ : p.Roots,15/(16*(Fintype.card p.Roots : ℝ)) := by
        simp only [Finset.prod_const,Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun r _ => (hm.1 r).le)
  have ht : (7/(32*(Fintype.card p.Roots : ℝ)))^3 ≤
      ∏ i : Fin 3,ActualCandidateMass.mass (codePairs p.scalar.codes) H
        (fun B => B = {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i})
        (fun d => x (.inr d)) := by
    calc
      _ = ∏ _ : Fin 3,7/(32*(Fintype.card p.Roots : ℝ)) := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hm.2 _)
  exact mul_le_mul hr ht (by positivity) (Finset.prod_nonneg fun r _ => hx.1 (.inl r))

include hmacro hbound in
theorem rooted_density_lower_of_near {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hnear : F-tolerance p ≤ H.edgePolynomial x) :
    frameFloor p/2 ≤ p.frame.weightedHomDensity H x := by
  have hp := candidate_product_lower p β F hmacro hbound H hH x hx
    ((sub_le_sub_left (min_le_left _ _) F).trans hnear)
  have hc := frame_density_deficit p F hmacro hbound H hH x hx
  have ht : tolerance p ≤ frameFloor p/(2*(6*p.frame.edges.card+1)) := min_le_right _ _
  have hden : (0:ℝ) < 2*(6*p.frame.edges.card+1) := by positivity
  have he := (le_div_iff₀ hden).mp ht
  have hgap : F-H.edgePolynomial x ≤ tolerance p := by linarith
  have hm := mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have htol := (tolerance_pos p).le
  nlinarith

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : RGraph V 3) (θ : V → Option p.Roots)

include hmacro hbound in
theorem completed_score_le (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    (ClockedCanonicalFrames.completed p G θ).edgePolynomial x ≤ F := by
  rw [ClockedCanonicalFrames.completed,RGraph.edgePolynomial_inverseImage]
  exact ClockedFrameCompletion.completed_score_le p F hmacro hbound (graph G θ) hθ.free _
    (pushforwardWeight_probability (collapse θ) x hx)

include hmacro hbound in
theorem score_le (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) : G.edgePolynomial x ≤ F :=
  (G.edgePolynomial_mono (ClockedCanonicalFrames.completed p G θ)
    (ClockedCanonicalFrames.edges_subset_completed p β G θ hθ) hx.1).trans
      (completed_score_le p β F hmacro hbound G θ hθ x hx)

include hmacro hbound in
theorem frame_density_lower_of_near (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) (hnear : F-tolerance p ≤ G.edgePolynomial x) :
    frameFloor p/2 ≤ p.frame.weightedHomDensity G x := by
  let y := pushforwardWeight (collapse θ) x
  have hy : ProbabilityWeights y := pushforwardWeight_probability (collapse θ) x hx
  have hmono := G.edgePolynomial_le_pushforward (graph G θ) (collapse θ) hθ.hom x hx.1
  have hp := candidate_product_lower p β F hmacro hbound (graph G θ) hθ.free y hy
    (((sub_le_sub_left (min_le_left _ _) F).trans hnear).trans hmono)
  have hcomplete : frameFloor p ≤
      p.frame.weightedHomDensity (ClockedCanonicalFrames.completed p G θ) x := by
    rw [ClockedCanonicalFrames.completed,RGraph.weightedHomDensity_inverseImage]
    exact (completed_frame_density p (graph G θ) hθ.free y).symm ▸ hp
  have hc := (p.frame.weightedHomDensity_sub_bounds G (ClockedCanonicalFrames.completed p G θ)
    (ClockedCanonicalFrames.edges_subset_completed p β G θ hθ) x hx).2
  have hu := completed_score_le p β F hmacro hbound G θ hθ x hx
  norm_num [Nat.factorial] at hc
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hu (G.edgePolynomial x))
    (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have ht : tolerance p ≤ frameFloor p/(2*(6*p.frame.edges.card+1)) := min_le_right _ _
  have he := (le_div_iff₀ (show (0:ℝ) < 2*(6*p.frame.edges.card+1) by positivity)).mp ht
  have hgap : F-G.edgePolynomial x ≤ tolerance p := by linarith
  have hgap' := mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have htol := (tolerance_pos p).le
  nlinarith

variable {X : ℕ → Type u} [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)]

include hmacro hbound in
theorem eventually_roleFrames
    (G : ∀ n,RGraph (X n) 3) (θ : ∀ n,X n → Option p.Roots)
    (hθ : ∀ n,Presents (p.rootedFamily β) (G n) (θ n))
    (x : ∀ n,X n → ℝ) (hx : ∀ n,ProbabilityWeights (x n))
    (hscore : Tendsto (fun n => (G n).edgePolynomial (x n)) atTop (𝓝 F))
    (hlower : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,∀ v,3*F-ε ≤ (G n).linkPolynomial (x n) v)
    (K : ℕ) :
    ∀ᶠ n in atTop,∀ S : Finset (X n),S.card ≤ K → p.HasRoleFrame (G n) (θ n) S := by
  let H n := ClockedCanonicalFrames.completed p (G n) (θ n)
  have hsub n : (G n).edges ⊆ (H n).edges :=
    ClockedCanonicalFrames.edges_subset_completed p β (G n) (θ n) (hθ n)
  have hupper n y (hy : ProbabilityWeights y) : (H n).edgePolynomial y ≤ F :=
    completed_score_le p β F hmacro hbound (G n) (θ n) (hθ n) y hy
  let A : ℝ := (K:ℝ)*Fintype.card (p.Roots ⊕ Fin 3)*p.frame.edges.card*(3-1).factorial
  let c := frameFloor p
  have hA : 0 ≤ A := by dsimp [A];positivity
  have hc : 0 < c := frameFloor_pos p
  let ε := c/(4*(A+1))
  have hε : 0 < ε := by dsimp [ε];positivity
  have hsmall : A*ε < c/2 := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (show 0 < 4*(A+1) by positivity)).mpr
    nlinarith [mul_nonneg hA hc.le]
  have hmiss := Density.eventually_uniform_missing_link_bound G H hsub x hx hupper hscore hlower hε
  have hnear : ∀ᶠ n in atTop,F-tolerance p ≤ (G n).edgePolynomial (x n) :=
    ((tendsto_order.mp hscore).1 _ (by linarith [tolerance_pos p])).mono (fun _ h => h.le)
  filter_upwards [hmiss,hnear] with n hn hnear S hS
  have hframe := frame_density_lower_of_near p β F hmacro hbound
    (G n) (θ n) (hθ n) (x n) (hx n) hnear
  have hcoef : (S.card:ℝ)*Fintype.card (p.Roots ⊕ Fin 3)*p.frame.edges.card*(3-1).factorial*ε ≤ A*ε := by
    dsimp [A]
    gcongr
  have hr := p.roleFrame_of_link_bounds β (G n) (completedTarget p (G n) (θ n))
    (ClockedFrameCompletion.completed_free p (graph (G n) (θ n)) (hθ n).free)
    (completed_code_fixed p (graph (G n) (θ n)))
    (collapse (θ n)) (original_to_target p β (G n) (θ n) (hθ n)) S (x n) (hx n) ε
    (fun y _ => hn y) (hcoef.trans_lt (hsmall.trans_le hframe))
  rwa [rootRole_collapse] at hr

end TuranUniversality.StructuralThree.ClockedUnifiedFrames
