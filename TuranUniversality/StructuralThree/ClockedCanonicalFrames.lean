module

public import TuranUniversality.StructuralThree.ClockedRawFrameDensity
public import TuranUniversality.StructuralThree.ClockedRoleFrames
public import TuranUniversality.Density.LinkDefects

@[expose] public section

/-! # Actual replacement frames in varying finite canonical hosts

The canonical presentation retains each data vertex separately and pools
only named root classes. Complete this actual target, pull it back to the
original carrier, and keep the original probability weights throughout.
Near-optimal score supplies a positive frame density; high minimum links
make every missing completion link small. A single finite sampling step
then synchronizes any bounded set of original vertices.
-/

noncomputable section

open Filter Topology
open scoped BigOperators Classical

namespace TuranUniversality.StructuralThree.ClockedCanonicalFrames

open Density TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedCanonicalPresentation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {V : Type u} [Fintype V] [DecidableEq V]
  (G : RGraph V 3) (θ : V → Option p.Roots)

def completedTarget : RGraph (p.Roots ⊕ Data θ) 3 :=
  ClockedFrameCompletion.completed p (graph G θ)

def completed : RGraph V 3 := (completedTarget p G θ).inverseImage (collapse θ)

theorem original_to_target (hθ : Presents (p.rootedFamily β) G θ) :
    G.IsHom (completedTarget p G θ) (collapse θ) := by
  intro e he
  exact ClockedFrameCompletion.edges_subset_completed p (graph G θ) (hθ.hom e he)

theorem edges_subset_completed (hθ : Presents (p.rootedFamily β) G θ) :
    G.edges ⊆ (completed p G θ).edges := by
  intro e he
  exact (RGraph.mem_inverseImage _ _ _).mpr ⟨G.uniform e he,original_to_target p β G θ hθ e he⟩

include hF hbound in
theorem completed_score_le (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) : (completed p G θ).edgePolynomial x ≤ F := by
  rw [completed,RGraph.edgePolynomial_inverseImage]
  exact ClockedFrameCompletion.completed_score_le p F hF.le hbound (graph G θ) hθ.free _
    (pushforwardWeight_probability (collapse θ) x hx)

include hF hbound in
theorem score_le (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) : G.edgePolynomial x ≤ F :=
  (G.edgePolynomial_mono (completed p G θ) (edges_subset_completed p β G θ hθ) hx.1).trans
    (completed_score_le p β F hF hbound G θ hθ x hx)

omit [Fintype V] [DecidableEq V] in
theorem rootRole_collapse : p.rootRole (collapse θ) = θ := by
  funext y
  change (collapse θ y).elim some (fun _ => none) = θ y
  cases h : θ y with
  | none =>
    rw [show collapse θ y = Sum.inr (⟨y,h⟩ : Data θ) from collapse_data θ ⟨y,h⟩]
    rfl
  | some r => rw [collapse_root θ y r h]; rfl

include hF hbound in
theorem frame_density_lower_of_near (hθ : Presents (p.rootedFamily β) G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x)
    (hnear : F - ClockedRawFrameDensity.tolerance p F ≤ G.edgePolynomial x) :
    ClockedRawFrameDensity.frameFloor p / 2 ≤ p.frame.weightedHomDensity G x := by
  let y := pushforwardWeight (collapse θ) x
  have hy : ProbabilityWeights y := pushforwardWeight_probability (collapse θ) x hx
  have hmono := G.edgePolynomial_le_pushforward (graph G θ) (collapse θ) hθ.hom x hx.1
  have hnear' : F - ClockedRawMargins.tolerance p F ≤ (graph G θ).edgePolynomial y :=
    ((sub_le_sub_left (min_le_left _ _) F).trans hnear).trans hmono
  have hprod := ClockedRawFrameDensity.candidate_product_lower p β F hF hbound
    (graph G θ) hθ.free y hy hnear'
  have hcomplete : ClockedRawFrameDensity.frameFloor p ≤
      p.frame.weightedHomDensity (completed p G θ) x := by
    rw [completed,RGraph.weightedHomDensity_inverseImage]
    exact (ClockedFrameCompletion.completed_frame_density p (graph G θ) hθ.free y).symm ▸ hprod
  have hc := (p.frame.weightedHomDensity_sub_bounds G (completed p G θ)
    (edges_subset_completed p β G θ hθ) x hx).2
  have hu := completed_score_le p β F hF hbound G θ hθ x hx
  norm_num [Nat.factorial] at hc
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hu (G.edgePolynomial x))
    (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have ht : ClockedRawFrameDensity.tolerance p F ≤
      ClockedRawFrameDensity.frameFloor p / (2*(6*p.frame.edges.card+1)) := min_le_right _ _
  have hden : (0:ℝ) < 2*(6*p.frame.edges.card+1) := by positivity
  have he := (le_div_iff₀ hden).mp ht
  have hgap : F-G.edgePolynomial x ≤ ClockedRawFrameDensity.tolerance p F := by linarith
  have hgap' := mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 6*p.frame.edges.card by positivity)
  have htol := (ClockedRawFrameDensity.tolerance_pos p F hF).le
  nlinarith

variable {X : ℕ → Type u} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]

include hF hbound in
/-- The same eventual index supplies frames for every set of at most K
vertices, on arbitrary varying finite carriers and original real weights. -/
theorem eventually_roleFrames
    (G : ∀ n, RGraph (X n) 3) (θ : ∀ n, X n → Option p.Roots)
    (hθ : ∀ n, Presents (p.rootedFamily β) (G n) (θ n))
    (x : ∀ n, X n → ℝ) (hx : ∀ n, ProbabilityWeights (x n))
    (hscore : Tendsto (fun n => (G n).edgePolynomial (x n)) atTop (𝓝 F))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      3*F-ε ≤ (G n).linkPolynomial (x n) v) (K : ℕ) :
    ∀ᶠ n in atTop, ∀ S : Finset (X n), S.card ≤ K → p.HasRoleFrame (G n) (θ n) S := by
  let H n := completed p (G n) (θ n)
  have hsub n : (G n).edges ⊆ (H n).edges := edges_subset_completed p β (G n) (θ n) (hθ n)
  have hupper n y (hy : ProbabilityWeights y) : (H n).edgePolynomial y ≤ F :=
    completed_score_le p β F hF hbound (G n) (θ n) (hθ n) y hy
  let A : ℝ := (K:ℝ)*Fintype.card (p.Roots ⊕ Fin 3)*p.frame.edges.card*(3-1).factorial
  let c := ClockedRawFrameDensity.frameFloor p
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 < c := ClockedRawFrameDensity.frameFloor_pos p
  let ε := c/(4*(A+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : A*ε < c/2 := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (show 0 < 4*(A+1) by positivity)).mpr
    nlinarith [mul_nonneg hA hc.le]
  have hmiss := Density.eventually_uniform_missing_link_bound G H hsub x hx hupper hscore hlower hε
  have hnear : ∀ᶠ n in atTop, F-ClockedRawFrameDensity.tolerance p F ≤
      (G n).edgePolynomial (x n) := by
    exact ((tendsto_order.mp hscore).1 _ (by
      have h := ClockedRawFrameDensity.tolerance_pos p F hF
      linarith)).mono (fun _ h => h.le)
  filter_upwards [hmiss,hnear] with n hn hnear S hS
  have hframe := frame_density_lower_of_near p β F hF hbound (G n) (θ n) (hθ n) (x n) (hx n) hnear
  have hcoef : (S.card:ℝ)*Fintype.card (p.Roots ⊕ Fin 3)*p.frame.edges.card*(3-1).factorial*ε ≤ A*ε := by
    dsimp [A]
    gcongr
  have hr := p.roleFrame_of_link_bounds β (G n) (completedTarget p (G n) (θ n))
    (ClockedFrameCompletion.completed_free p (graph (G n) (θ n)) (hθ n).free)
    (ClockedFrameCompletion.completed_code_fixed p (graph (G n) (θ n)))
    (collapse (θ n)) (original_to_target p β (G n) (θ n) (hθ n)) S (x n) (hx n) ε
    (fun y _ => hn y) (hcoef.trans_lt (hsmall.trans_le hframe))
  rwa [rootRole_collapse] at hr

end TuranUniversality.StructuralThree.ClockedCanonicalFrames
