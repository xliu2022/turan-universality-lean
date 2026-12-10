module

public import TuranUniversality.StructuralThree.ClockedUnifiedStability
public import TuranUniversality.StructuralThree.ClockedRootedTransfer

@[expose] public section

/-! # Whole ordinary transfer for every input of the actual compiler

Every ordinary near-extremal sequence has a canonical approximation on
its original vertex carriers with vanishing normalized edge edits. Every
ordinary extremal profile is consequently a limit of actual rooted-free
weighted graphs with a complete root clique and complete root codes.
The statements cover both halting and nonhalting inputs without an
additional transfer, extension, or localization hypothesis.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedAllInputTransfer

open Density Stability TuranUniversality.Computation ClockedFixedParameters Effective
  RootedCanonicalClass RootedCanonicalPresentation ClockedVertexExtension
  ClockedCanonicalFrames ClockedOrdinaryTransfer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v

/-- Genuine same-carrier ordinary edit stability for the primitive-recursive
family, at its actual density, on every binary input. -/
theorem edit_approximation (p : Parameters) (β : BinaryWord)
    {I : Type v} {V : I → Type u}
    [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
    (G : ∀ i,RGraph (V i) 3)
    (hG : ∀ i,familyFree (ClockedOrdinaryCompiler.family p β) (G i))
    (hn : ∀ i,0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6))) :
    ∃ H : ∀ i,RGraph (V i) 3,
      (∀ i,(H i).edges ⊆ (G i).edges) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) ∧
      Tendsto (fun i => ((H i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      (∀ A : FiniteGraph 3,
        Tendsto (fun i => A.2.homDensity (G i)-A.2.homDensity (H i)) l (𝓝 0)) ∧
      ∀ᶠ i in l,Canonical (p.rootedFamily β) (H i) := by
  classical
  have hGold i : familyFree (ClockedWordHalting.family p.padding p.scalar β) (G i) :=
    fun A hA => hG i A (ClockedOrdinaryCompiler.original_subset p β hA)
  rw [ClockedOrdinaryCompiler.density_eq] at hlim ⊢
  let F := familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6
  obtain ⟨δ,_,hsmall,hcan⟩ := eventually_good_induced_of_degreeStable
    (freeClass p β) (canonicalClass p β) (by decide)
    (ClockedDegreeStability.free_homClosed p β) (ClockedUnifiedStability.density_value_pos p β)
    (ClockedUnifiedStability.polynomial_bound_at_density p β)
    (ClockedUnifiedStability.degree_stable_at_density p β) G hGold hn l hsize hlim
  let S i := goodVertices (G i) F δ
  have hsmall' : Tendsto (fun i => ((Finset.univ \ S i).card : ℝ)/
      Fintype.card (V i)) l (𝓝 0) := by
    have heq i : Finset.univ \ S i = (G i).lowDegreeSet F δ :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
    simpa only [heq] using hsmall
  let H i := (G i).keepVertices (S i)
  have hedit : Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) :=
    RGraph.keepVertices_edit_ratio_tendsto_zero G (by decide) hn S l hsmall'
  refine ⟨H,fun i => (G i).keepVertices_subset (S i),hedit,
    RGraph.keepVertices_edge_ratio_tendsto G (by decide) hn S l hsmall' hlim,
    ClockedNearExtremal.homDensity_sub_tendsto_zero_of_edit G H hn l hedit,?_⟩
  filter_upwards [hcan] with i hi
  obtain ⟨f,hf⟩ := (G i).keepVertices_hom_induced (S i) (Finset.card_pos.mp hi.1)
  exact hi.2.of_hom hf

theorem ordinary_subset_canonical (p : Parameters) (β : BinaryWord) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ⊆
      ClockedOrdinaryTransfer.extremal p β := by
  classical
  intro W hW
  obtain ⟨G,hpos,hfree,hsize,hprof,hedge⟩ :=
    SetFamily.exists_extremal_homFree_sequence (ClockedOrdinaryCompiler.family p β) W hW
  have hval : Tendsto (fun n => ((G n).2.edges.card : ℝ)/
      (Fintype.card (Fin (G n).1) : ℝ)^3) atTop
      (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) := by
    have h := hedge.div_const 6
    convert h using 1
    funext n
    rw [RGraph.oneEdge_homDensity]
    norm_num [Nat.factorial]
    ring
  obtain ⟨H,_,_,_,hcoords,hcan⟩ := edit_approximation p β
    (fun n => (G n).2) (fun n => familyHomFree_free _ _ (hfree n))
    (by simpa only [Fintype.card_fin] using hpos) atTop
    (by simpa only [Fintype.card_fin] using hsize) hval
  have hHprof : Tendsto (fun n => SetFamily.weightedProfile (H n)
      (fun _ => (Fintype.card (Fin (G n).1) : ℝ)⁻¹)) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro A
    have h := ((tendsto_pi_nhds.mp hprof) A).sub (hcoords A)
    simpa only [SetFamily.profile,SetFamily.weightedProfile,RGraph.weightedHomDensity_uniform,
      sub_sub_cancel,sub_zero] using h
  refine ⟨?_,?_⟩
  · apply isClosed_closure.mem_of_tendsto hHprof
    filter_upwards [hcan] with n hn
    apply subset_closure
    let : Nonempty (Fin (G n).1) := ⟨⟨0,hpos n⟩⟩
    exact weightedProfile_mem p β (H n) hn _ probabilityWeights_uniform
  · change W (SetFamily.edgeTest 3) = (Nat.factorial 3 : ℝ)*
      (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)
    rw [show W (SetFamily.edgeTest 3) =
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) from hW.2]
    norm_num [Nat.factorial]
    ring

/-- Equality of the actual ordinary extremal space and the genuine
canonical weighted extremal space, with no branch assumption. -/
theorem extremal_eq_canonical (p : Parameters) (β : BinaryWord) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) =
      ClockedOrdinaryTransfer.extremal p β :=
  Set.Subset.antisymm (ordinary_subset_canonical p β)
    (ClockedOrdinaryTransfer.canonical_subset_ordinary p β)

theorem exists_canonical_sequence (p : Parameters) (β : BinaryWord)
    (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β)) :
    ∃ (G : ℕ → FiniteGraph 3) (x : ∀ n,Fin (G n).1 → ℝ),
      (∀ n,Canonical (p.rootedFamily β) (G n).2) ∧
      (∀ n,ProbabilityWeights (x n)) ∧
      Tendsto (fun n => (G n).2.edgePolynomial (x n)) atTop
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      Tendsto (fun n => SetFamily.weightedProfile (G n).2 (x n)) atTop (𝓝 W) := by
  have hw := ordinary_subset_canonical p β hW
  obtain ⟨G,x,hG,hx,hprof⟩ := SetFamily.exists_weighted_sequence _ W hw.1
  refine ⟨G,x,hG,hx,?_,hprof⟩
  have he := ((tendsto_pi_nhds.mp hprof) (SetFamily.edgeTest 3)).div_const 6
  rw [hW.2] at he
  simpa only [SetFamily.weightedProfile,SetFamily.edgeTest,RGraph.weightedHomDensity_oneEdge,
    show (Nat.factorial 3 : ℝ) = 6 by norm_num,
    mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] using he

/-- Whole ordinary extremal limits are represented by genuine finite
rooted-free graphs with complete roots and codes, for every input. -/
theorem exists_rooted_sequence (p : Parameters) (β : BinaryWord)
    (W : SetFamily.Profile 3)
    (hW : W ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β)) :
    ∃ (N : ℕ → ℕ) (θ : ∀ n,Fin (N n) → Option p.Roots)
      (H : ∀ n,RGraph (p.Roots ⊕ Data (θ n)) 3)
      (x : ∀ n,p.Roots ⊕ Data (θ n) → ℝ),
      (∀ n,RootedGraphPatterns.Free (p.rootedFamily β) (H n)) ∧
      (∀ n,ProbabilityWeights (x n)) ∧
      (∀ n,(Weighted.RootedModel.ofRGraph (H n)).rootTriples = Finset.univ.powersetCard 3) ∧
      (∀ n,ActualCodeCompletion.graph (codePairs p.scalar.codes) (H n) = H n) ∧
      Tendsto (fun n => (H n).edgePolynomial (x n)) atTop
        (𝓝 (familyTuranDensity (ClockedOrdinaryCompiler.family p β)/6)) ∧
      Tendsto (fun n => SetFamily.weightedProfile (H n) (x n)) atTop (𝓝 W) := by
  obtain ⟨G,x,hG,hx,hscore,hprof⟩ := exists_canonical_sequence p β W hW
  rw [ClockedOrdinaryCompiler.density_eq] at hscore ⊢
  obtain ⟨θ,_,hfree,hy,hs,hp⟩ := ClockedRootedTransfer.completion_sequence p β _
    (ClockedUnifiedStability.macro_le_density_value p β)
    (ClockedUnifiedStability.decorated_bound_at_density p β) atTop
    (fun n => (G n).2) hG x hx hscore W hprof
  exact ⟨fun n => (G n).1,θ,fun n => completedTarget p (G n).2 (θ n),
    fun n => pushforwardWeight (collapse (θ n)) (x n),hfree,hy,
    fun n => ClockedFrameCompletion.completed_rootTriples p (graph (G n).2 (θ n)),
    fun n => ClockedFrameCompletion.completed_code_fixed p (graph (G n).2 (θ n)),hs,hp⟩

end TuranUniversality.StructuralThree.ClockedAllInputTransfer
