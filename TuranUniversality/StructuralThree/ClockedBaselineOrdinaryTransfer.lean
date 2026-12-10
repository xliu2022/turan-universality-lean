module

public import TuranUniversality.StructuralThree.ClockedOrdinaryCompletion
public import TuranUniversality.StructuralThree.ClockedBaselineRounding
public import TuranUniversality.StructuralThree.ClockedCandidateBaseline
public import TuranUniversality.Density.FinitePatternExcessPullback

@[expose] public section

/-! # From rooted original-weight excess to the public ordinary edit statement

The already proved ordinary repair and actual quotient-fiber weights are
used here without changing the original carrier. This transfer lemma keeps
the rooted extra-edge assertion explicit; the clocked nonhalting theorem
supplies it separately.
-/

namespace TuranUniversality.StructuralThree.ClockedBaselineOrdinaryTransfer

open Density Filter TuranUniversality.Computation Effective ClockedFixedParameters
  RootedCanonicalClass RootedCanonicalPresentation
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

theorem stable_of_rooted_excess (p : Parameters) (β : BinaryWord)
    (hπ : familyTuranDensity (ClockedOrdinaryCompiler.family p β) / 6 = p.scalar.macroMaximum)
    (hrooted : ∀ (Data : ℕ → Type) [∀ i,Fintype (Data i)] [∀ i,DecidableEq (Data i)]
      (H : ∀ i,RGraph (p.Roots ⊕ Data i) 3),
      (∀ i,RootedGraphPatterns.Free (p.rootedFamily β) (H i)) →
      ∀ (x : ∀ i,p.Roots ⊕ Data i → ℝ), (∀ i,ProbabilityWeights (x i)) →
      Tendsto (fun i => (H i).edgePolynomial (x i)) atTop (𝓝 p.scalar.macroMaximum) →
      Tendsto (fun i => ((H i).edgeDifference (ClockedCandidateBaseline.graph p (H i))).edgePolynomial (x i))
        atTop (𝓝 0)) :
    Registry.Structural.StableWithPattern (ClockedOrdinaryCompiler.family p β)
      p.numberedBaselinePattern p.baselineCounts := by
  classical
  intro n G hn hsize hfree hlimit
  have hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (Fin (n i)) : ℝ)^3)
      atTop (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) := by
    convert hlimit.div_const 6 using 1
    funext i
    rw [RGraph.oneEdge_homDensity]
    norm_num [Nat.factorial]
    ring
  obtain ⟨θ,H,hH,_,_,hy,hGK,hHlim,_⟩ :=
    ClockedOrdinaryCompletion.completed_edit_approximation p β G hfree
      (by simpa using hn) atTop (by simpa using hsize) hlim
  let x (i : ℕ) (_ : Fin (n i)) : ℝ := (n i : ℝ)⁻¹
  let f (i : ℕ) := collapse (θ i)
  let y (i : ℕ) := pushforwardWeight (f i) (x i)
  let K (i : ℕ) := (H i).inverseImage (f i)
  let ρ (i : ℕ) := ClockedCandidateBaseline.role p (H i) ∘ f i
  have hx (i : ℕ) : ProbabilityWeights (x i) := by
    have hi : (0 : ℝ) < n i := by exact_mod_cast hn i
    exact ⟨fun _ => inv_nonneg.mpr hi.le,by simp [x,hi.ne']⟩
  have hy' : ∀ i,ProbabilityWeights (y i) := by simpa only [y,f,x,Fintype.card_fin] using hy
  have hHlim' : Tendsto (fun i => (H i).edgePolynomial (y i)) atTop (𝓝 p.scalar.macroMaximum) := by
    simpa only [y,f,x,Fintype.card_fin,hπ] using hHlim
  have hraw := hrooted (fun i => Data (θ i)) H hH y hy' hHlim'
  have hraw' : Tendsto (fun i => ((H i).edgeDifference
      (p.baselinePattern.graph (ClockedCandidateBaseline.role p (H i)))).edgePolynomial
      (pushforwardWeight (f i) (x i))) atTop (𝓝 0) := by
    simpa only [ClockedCandidateBaseline.graph_eq_pattern,y] using hraw
  have hextra := p.baselinePattern.inverseImage_excess_tendsto_zero H
    (fun i => ClockedCandidateBaseline.role p (H i)) f x (fun i => (hx i).1) hraw'
  have hKlim : Tendsto (fun i => (K i).edgePolynomial (x i)) atTop (𝓝 p.scalar.macroMaximum) := by
    simpa only [K,RGraph.edgePolynomial_inverseImage,y] using hHlim'
  obtain ⟨σ,hσ,hKσ⟩ := p.baseline_round_of_excess n K ρ hn hsize hKlim hextra
  refine ⟨σ,hσ,?_⟩
  have hGK' : Tendsto (fun i => (G i).normalizedEditDistance (K i)) atTop (𝓝 0) := hGK
  exact RGraph.normalizedEditDistance_tendsto_zero_trans G K
    (fun i => p.numberedBaselinePattern.graph (σ i)) atTop hGK' hKσ

end TuranUniversality.StructuralThree.ClockedBaselineOrdinaryTransfer
