module

public import TuranUniversality.StructuralThree.ClockedOrdinaryTransfer

@[expose] public section

/-! # Actual rooted weighted sequences for ordinary extremal limits

Collapse the genuine root classes of a canonical host, retain every data
vertex, and perform the proved legal root/code/block completion. The
weights are the actual fiber sums of the source probability weighting.
The common global bound controls every added-edge coordinate, so the
resulting rooted graphs converge to the original ordinary profile.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedRootedTransfer

open Density TuranUniversality.Computation ClockedFixedParameters RootedCanonicalClass
  RootedCanonicalPresentation Effective ClockedCompletedUpper ClockedCanonicalFrames

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v

theorem completion_sequence (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{u} p β F)
    {I : Type v} {X : I → Type u}
    [∀ i, DecidableEq (X i)] [∀ i, Fintype (X i)]
    (l : Filter I) (G : ∀ i, RGraph (X i) 3)
    (hG : ∀ i, Canonical (p.rootedFamily β) (G i))
    (x : ∀ i, X i → ℝ) (hx : ∀ i, ProbabilityWeights (x i))
    (hscore : Tendsto (fun i => (G i).edgePolynomial (x i)) l (𝓝 F))
    (W : SetFamily.Profile 3)
    (hprof : Tendsto (fun i => SetFamily.weightedProfile (G i) (x i)) l (𝓝 W)) :
    ∃ θ : ∀ i, X i → Option p.Roots,
      (∀ i, Presents (p.rootedFamily β) (G i) (θ i)) ∧
      let H i := completedTarget p (G i) (θ i)
      let y i := pushforwardWeight (collapse (θ i)) (x i)
      (∀ i, RootedGraphPatterns.Free (p.rootedFamily β) (H i)) ∧
      (∀ i, ProbabilityWeights (y i)) ∧
      Tendsto (fun i => (H i).edgePolynomial (y i)) l (𝓝 F) ∧
      Tendsto (fun i => SetFamily.weightedProfile (H i) (y i)) l (𝓝 W) := by
  classical
  choose θ hθ using fun i => (canonical_iff_presents (p.rootedFamily β) (G i)).mp (hG i)
  let H i := completedTarget p (G i) (θ i)
  let J i := completed p (G i) (θ i)
  let y i := pushforwardWeight (collapse (θ i)) (x i)
  have hy i : ProbabilityWeights (y i) := pushforwardWeight_probability _ _ (hx i)
  have hfree i : RootedGraphPatterns.Free (p.rootedFamily β) (H i) :=
    ClockedFrameCompletion.completed_free p (graph (G i) (θ i)) (hθ i).free
  have hsub i : (G i).edges ⊆ (J i).edges :=
    edges_subset_completed p β (G i) (θ i) (hθ i)
  have heq i : (J i).edgePolynomial (x i) = (H i).edgePolynomial (y i) :=
    RGraph.edgePolynomial_inverseImage _ _ _
  have hu i : (J i).edgePolynomial (x i) ≤ F := by
    rw [heq]
    exact ClockedGlobalUpper.rooted_score_le p β F hmacro hbound (H i) (hfree i) (y i) (hy i)
  have hJscore : Tendsto (fun i => (J i).edgePolynomial (x i)) l (𝓝 F) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hscore tendsto_const_nhds
      (fun i => (G i).edgePolynomial_mono (J i) (hsub i) (hx i).1) hu
  refine ⟨θ,hθ,hfree,hy,?_,?_⟩
  · simpa only [heq] using hJscore
  · apply tendsto_pi_nhds.mpr
    intro A
    have hd := A.2.weightedHomDensity_sub_tendsto_zero_of_completion G J hsub x hx l F hu hscore
    have h := hd.add ((tendsto_pi_nhds.mp hprof) A)
    simpa only [J,completed,SetFamily.weightedProfile,RGraph.weightedHomDensity_inverseImage,
      sub_add_cancel,zero_add] using h

/-- Every ordinary extremal point of the actual primitive-recursive
catalogue is the limit of genuine rooted-free weighted finite graphs.
The finite data carriers are subtypes of the original numbered vertices. -/
theorem exists_rooted_sequence_of_halts (p : Parameters) (β : BinaryWord)
    (hβ : WordHalts β) (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β)) :
    ∃ (N : ℕ → ℕ) (θ : ∀ n, Fin (N n) → Option p.Roots)
      (H : ∀ n, RGraph (p.Roots ⊕ Data (θ n)) 3)
      (x : ∀ n, p.Roots ⊕ Data (θ n) → ℝ),
      (∀ n, RootedGraphPatterns.Free (p.rootedFamily β) (H n)) ∧
      (∀ n, ProbabilityWeights (x n)) ∧
      (∀ n, (Weighted.RootedModel.ofRGraph (H n)).rootTriples = Finset.univ.powersetCard 3) ∧
      (∀ n, ActualCodeCompletion.graph (codePairs p.scalar.codes) (H n) = H n) ∧
      Tendsto (fun n => (H n).edgePolynomial (x n)) atTop
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 W) := by
  obtain ⟨G,x,hG,hx,hscore,hprof⟩ :=
    ClockedOrdinaryTransfer.exists_canonical_sequence_of_halts p β hβ W hW
  obtain ⟨v,F,hv,hF,_,hd,_,_,_,_⟩ :=
    ClockedExactDensity.halting_optimizers_exact_density.{0} p β hβ
  have hbound : DecoratedUpperBound.{0} p β F :=
    decorated_bound_of_completed p β (canonicalHistory p β hβ) F hF.le
      (fun b q hq => (hv b).2.2.1 q hq)
  have hvF : familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6 = F := by
    rw [hd,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  rw [hvF] at hscore ⊢
  obtain ⟨θ,_,hfree,hy,hs,hp⟩ := completion_sequence p β F hF.le hbound atTop
    (fun n => (G n).2) hG x hx hscore W hprof
  exact ⟨fun n => (G n).1,θ,fun n => completedTarget p (G n).2 (θ n),
    fun n => pushforwardWeight (collapse (θ n)) (x n),hfree,hy,
    fun n => ClockedFrameCompletion.completed_rootTriples p (graph (G n).2 (θ n)),
    fun n => ClockedFrameCompletion.completed_code_fixed p (graph (G n).2 (θ n)),hs,hp⟩

end TuranUniversality.StructuralThree.ClockedRootedTransfer
