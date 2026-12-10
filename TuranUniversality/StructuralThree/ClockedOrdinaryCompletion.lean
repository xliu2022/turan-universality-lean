module

public import TuranUniversality.StructuralThree.ClockedAllInputTransfer

@[expose] public section

/-! # Completed rooted presentations on the original ordinary vertices

For an arbitrary near-extremal ordinary sequence, the canonical repair
and legal root/code/block completion together change only a vanishing
fraction of triples. The quotient weights are exactly the original
uniform fiber masses, and the completed graph is pulled back along the
actual root/data role map on the same vertex carrier.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedOrdinaryCompletion

open Density TuranUniversality.Computation ClockedFixedParameters Effective
  RootedCanonicalClass RootedCanonicalPresentation ClockedCanonicalFrames

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v

theorem completed_edit_approximation (p : Parameters) (β : BinaryWord)
    {I : Type v} {V : I → Type u}
    [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
    (G : ∀ i,RGraph (V i) 3)
    (hG : ∀ i,familyFree (ClockedOrdinaryCompiler.family p β) (G i))
    (hn : ∀ i,0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6))) :
    ∃ (θ : ∀ i,V i → Option p.Roots)
      (H : ∀ i,RGraph (p.Roots ⊕ Data (θ i)) 3),
      (∀ i,RootedGraphPatterns.Free (p.rootedFamily β) (H i)) ∧
      (∀ i,(Weighted.RootedModel.ofRGraph (H i)).rootTriples = Finset.univ.powersetCard 3) ∧
      (∀ i,ActualCodeCompletion.graph (codePairs p.scalar.codes) (H i) = H i) ∧
      let y i := pushforwardWeight (collapse (θ i))
        (fun _ : V i => (Fintype.card (V i) : ℝ)⁻¹)
      let K i := (H i).inverseImage (collapse (θ i))
      (∀ i,ProbabilityWeights (y i)) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (K i)) l (𝓝 0) ∧
      Tendsto (fun i => (H i).edgePolynomial (y i)) l
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      ∀ i (A : FiniteGraph 3),A.2.homDensity (K i) = A.2.weightedHomDensity (H i) (y i) := by
  classical
  obtain ⟨J₀,_,hGJ₀,hJ₀lim,_,hJ₀⟩ :=
    ClockedAllInputTransfer.edit_approximation p β G hG hn l hsize hlim
  have hcan_exists i : ∃ O : RGraph (V i) 3,Canonical (p.rootedFamily β) O := by
    obtain ⟨O,_,hcan,_,_,_⟩ := RootedCanonicalStructure.exists_canonical_symmetrization
      (p.rootedFamily β) _ le_rfl (G i)
      (fun A hA => hG i A (ClockedOrdinaryCompiler.original_subset p β hA))
    exact ⟨O,hcan⟩
  choose O hO using hcan_exists
  let J i := if Canonical (p.rootedFamily β) (J₀ i) then J₀ i else O i
  have hJ i : Canonical (p.rootedFamily β) (J i) := by
    dsimp only [J]
    split_ifs with h
    · exact h
    · exact hO i
  have hJeq : ∀ᶠ i in l,J i = J₀ i := hJ₀.mono fun i hi => ite_eq_left hi
  have hGJ : Tendsto (fun i => (G i).normalizedEditDistance (J i)) l (𝓝 0) :=
    hGJ₀.congr' (hJeq.mono fun i hi => by
      change (G i).normalizedEditDistance (J₀ i) = (G i).normalizedEditDistance (J i)
      rw [hi])
  let x i (_ : V i) : ℝ := (Fintype.card (V i) : ℝ)⁻¹
  have hx i : ProbabilityWeights (x i) := by
    let : Nonempty (V i) := Fintype.card_pos_iff.mp (hn i)
    exact probabilityWeights_uniform
  have hJlim : Tendsto (fun i => ((J i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) :=
    hJ₀lim.congr' (hJeq.mono fun i hi => by
      change ((J₀ i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3 =
        ((J i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3
      rw [hi])
  have hJscore : Tendsto (fun i => (J i).edgePolynomial (x i)) l
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) := by
    simpa only [x,RGraph.edgePolynomial_uniform,inv_pow,div_eq_mul_inv] using hJlim
  choose θ hθ using fun i => (canonical_iff_presents (p.rootedFamily β) (J i)).mp (hJ i)
  let H i := completedTarget p (J i) (θ i)
  let K i := ClockedCanonicalFrames.completed p (J i) (θ i)
  let y i := pushforwardWeight (collapse (θ i)) (x i)
  have hy i : ProbabilityWeights (y i) := pushforwardWeight_probability _ _ (hx i)
  have hfree i : RootedGraphPatterns.Free (p.rootedFamily β) (H i) :=
    ClockedFrameCompletion.completed_free p (graph (J i) (θ i)) (hθ i).free
  have hsub i : (J i).edges ⊆ (K i).edges := edges_subset_completed p β (J i) (θ i) (hθ i)
  have hu i : (K i).edgePolynomial (x i) ≤
      familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6 := by
    rw [ClockedOrdinaryCompiler.density_eq]
    exact ClockedUnifiedFrames.completed_score_le p β _
      (ClockedUnifiedStability.macro_le_density_value p β)
      (ClockedUnifiedStability.decorated_bound_at_density p β) (J i) (θ i) (hθ i) (x i) (hx i)
  have hKscore := tendsto_of_tendsto_of_tendsto_of_le_of_le hJscore tendsto_const_nhds
    (fun i => (J i).edgePolynomial_mono (K i) (hsub i) (hx i).1) hu
  have hJK : Tendsto (fun i => (J i).normalizedEditDistance (K i)) l (𝓝 0) := by
    have ht := hKscore.sub hJscore
    simp only [sub_self] at ht
    apply ht.congr'
    exact Eventually.of_forall fun i => (RGraph.normalizedEditDistance_eq_sub (hsub i)).symm
  refine ⟨θ,H,hfree,
    fun i => ClockedFrameCompletion.completed_rootTriples p (graph (J i) (θ i)),
    fun i => ClockedFrameCompletion.completed_code_fixed p (graph (J i) (θ i)),hy,
    RGraph.normalizedEditDistance_tendsto_zero_trans G J K l hGJ hJK,?_,?_⟩
  · simpa only [K,ClockedCanonicalFrames.completed,RGraph.edgePolynomial_inverseImage] using hKscore
  · intro i A
    rw [← RGraph.weightedHomDensity_uniform A.2]
    exact RGraph.weightedHomDensity_inverseImage A.2 (H i) (collapse (θ i)) (x i)

end TuranUniversality.StructuralThree.ClockedOrdinaryCompletion
