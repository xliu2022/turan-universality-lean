module

public import TuranUniversality.StructuralThree.ClockedDegreeStability
public import TuranUniversality.Hypergraph.VertexDeletion
public import TuranUniversality.Density.EditDistance

@[expose] public section

/-! # Actual ordinary near-extremal edit stability in the halting branch

The input is an arbitrary sequence of ordinary forbidden-free graphs.
The canonical approximation uses the same vertices and deletes only edges
meeting the actual low-degree set. Its normalized edit distance tends to
zero, so every finite homomorphism-density coordinate has the same limit.
The primitive-recursive enlarged compiler has the same conclusion.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedNearExtremal

open Stability TuranUniversality.Computation ClockedFixedParameters
  RootedCanonicalClass ClockedVertexExtension ClockedDegreeStability

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v

theorem density_pos (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    0 < familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6 := by
  obtain ⟨_,F,_,hF,hd,_⟩ :=
    ClockedExactDensity.halting_optimizers_exact_density.{0} p β hβ
  rw [hd,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  have h := p.theta_gt_three_quarters
  unfold Parameters.theta at h
  linarith

theorem polynomial_bound (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    PolynomialBound (freeClass.{u} p β)
      (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) := by
  obtain ⟨_,F,_,_,hd,_,_,_,_,hglobal⟩ :=
    ClockedExactDensity.halting_optimizers_exact_density.{u} p β hβ
  rw [hd,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact fun {_} _ _ G hG x hx => hglobal _ G hG x hx

theorem eventually_canonical_induced_of_halts
    (p : Parameters) (β : BinaryWord) (hβ : WordHalts β)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) 3)
    (hG : ∀ i, familyFree (ClockedWordHalting.family p.padding p.scalar β) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6))) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun i => (((G i).lowDegreeSet
        (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) δ).card : ℝ)/
          Fintype.card (V i)) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 < (goodVertices (G i)
        (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) δ).card ∧
        Canonical (p.rootedFamily β) ((G i).induced (goodVertices (G i)
          (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) δ)) :=
  eventually_good_induced_of_degreeStable (freeClass p β) (canonicalClass p β)
    (by decide) (free_homClosed p β) (density_pos p β hβ) (polynomial_bound p β hβ)
    (degree_stable_of_halts p β hβ) G hG hn l hsize hlim

/-- A genuine deletion on the original finite carrier, with all structural
premises supplied by the actual clocked family and literal WordHalts. -/
theorem edit_approximation_of_halts
    (p : Parameters) (β : BinaryWord) (hβ : WordHalts β)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) 3)
    (hG : ∀ i, familyFree (ClockedWordHalting.family p.padding p.scalar β) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6))) :
    ∃ H : ∀ i, RGraph (V i) 3,
      (∀ i, (H i).edges ⊆ (G i).edges) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) ∧
      Tendsto (fun i => ((H i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
        (𝓝 (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6)) ∧
      ∀ᶠ i in l, Canonical (p.rootedFamily β) (H i) := by
  classical
  obtain ⟨δ,_,hsmall,hcan⟩ :=
    eventually_canonical_induced_of_halts p β hβ G hG hn l hsize hlim
  let S i := goodVertices (G i)
    (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) δ
  have hsmall' : Tendsto (fun i => ((Finset.univ \ S i).card : ℝ)/
      Fintype.card (V i)) l (𝓝 0) := by
    have heq i : Finset.univ \ S i = (G i).lowDegreeSet
        (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) δ :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
    simpa only [heq] using hsmall
  refine ⟨fun i => (G i).keepVertices (S i),fun i => (G i).keepVertices_subset (S i),
    RGraph.keepVertices_edit_ratio_tendsto_zero G (by decide) hn S l hsmall',
    RGraph.keepVertices_edge_ratio_tendsto G (by decide) hn S l hsmall' hlim,?_⟩
  filter_upwards [hcan] with i hi
  obtain ⟨f,hf⟩ := (G i).keepVertices_hom_induced (S i) (Finset.card_pos.mp hi.1)
  exact hi.2.of_hom hf

/-- Vanishing actual edit distance preserves every finite test coordinate,
even when the finite carrier changes along the filter. -/
theorem homDensity_sub_tendsto_zero_of_edit
    {r : ℕ} {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G H : ∀ i, RGraph (V i) r) (hn : ∀ i, 0 < Fintype.card (V i))
    (l : Filter I) (hedit : Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0))
    (A : FiniteGraph r) :
    Tendsto (fun i => A.2.homDensity (G i)-A.2.homDensity (H i)) l (𝓝 0) := by
  have hx i : ProbabilityWeights (fun _ : V i => (Fintype.card (V i) : ℝ)⁻¹) := by
    let : Nonempty (V i) := Fintype.card_pos_iff.mp (hn i)
    exact probabilityWeights_uniform
  have hm : Tendsto (fun i => ((G i).edgeSymmDifference (H i)).edgePolynomial
      (fun _ => (Fintype.card (V i) : ℝ)⁻¹)) l (𝓝 0) := by
    simpa only [RGraph.normalizedEditDistance_eq_polynomial] using hedit
  simpa only [RGraph.weightedHomDensity_uniform] using
    A.2.weightedHomDensity_sub_tendsto_zero_of_mismatch G H _ hx l hm

/-- The same actual edit theorem applies to the primitive-recursive
ordinary output, at that output's own exact Turán density. -/
theorem compiled_edit_approximation_of_halts
    (p : Parameters) (β : BinaryWord) (hβ : WordHalts β)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) 3)
    (hG : ∀ i, familyFree (Effective.ClockedOrdinaryCompiler.family p β) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
      (𝓝 (familyTuranDensity (Effective.ClockedOrdinaryCompiler.family p β)/6))) :
    ∃ H : ∀ i, RGraph (V i) 3,
      (∀ i, (H i).edges ⊆ (G i).edges) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) ∧
      Tendsto (fun i => ((H i).edges.card : ℝ)/(Fintype.card (V i) : ℝ)^3) l
        (𝓝 (familyTuranDensity (Effective.ClockedOrdinaryCompiler.family p β)/6)) ∧
      (∀ A : FiniteGraph 3,
        Tendsto (fun i => A.2.homDensity (G i)-A.2.homDensity (H i)) l (𝓝 0)) ∧
      ∀ᶠ i in l, Canonical (p.rootedFamily β) (H i) := by
  have hGold i : familyFree (ClockedWordHalting.family p.padding p.scalar β) (G i) :=
    fun A hA => hG i A (Effective.ClockedOrdinaryCompiler.original_subset p β hA)
  rw [Effective.ClockedOrdinaryCompiler.density_eq] at hlim ⊢
  obtain ⟨H,hsub,hedit,hscore,hcan⟩ :=
    edit_approximation_of_halts p β hβ G hGold hn l hsize hlim
  exact ⟨H,hsub,hedit,hscore,homDensity_sub_tendsto_zero_of_edit G H hn l hedit,hcan⟩

end TuranUniversality.StructuralThree.ClockedNearExtremal
