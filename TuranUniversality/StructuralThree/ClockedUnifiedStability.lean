module

public import TuranUniversality.StructuralThree.ClockedUnifiedFrames
public import TuranUniversality.StructuralThree.ClockedDegreeStability
public import TuranUniversality.StructuralThree.ClockedBaselineProfile
public import TuranUniversality.StructuralThree.ClockedNonhaltingBounds

@[expose] public section

/-! # Actual ordinary degree stability on every input

The unified original-weight frame theorem supplies the finite extension
also at the macro boundary. Exact canonical symmetrization and the proved
finite Psi theorem then give degree stability for every input, at its true
ordinary Turán density. Both scalar and machine cases are discharged.
-/

noncomputable section

open Filter Topology

namespace TuranUniversality.StructuralThree.ClockedUnifiedStability

open Density Stability TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  RootedCanonicalClass RootedCanonicalPresentation ClockedVertexExtension Effective

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hmacro : p.scalar.macroMaximum ≤ F)
  (hbound : DecoratedUpperBound.{u} p β F)

include hmacro hbound in
theorem uniform_roleFrames (K : ℕ) :
    ∃ ε : ℝ,0 < ε ∧ ∃ N : ℕ,UniformRoleFrames.{u} p β K (3*F-ε) N := by
  classical
  by_contra h
  simp only [UniformRoleFrames] at h
  push Not at h
  have hcounter (n : ℕ) := h (((n:ℝ)+1)⁻¹) (by positivity) (n+1)
  choose X decX finX G θ hθ hsize hmin S hS hbad using hcounter
  let : ∀ n,DecidableEq (X n) := decX
  let : ∀ n,Fintype (X n) := finX
  have hn n : 0 < Fintype.card (X n) := by have hh := hsize n;omega
  let x n (_ : X n) : ℝ := (Fintype.card (X n) : ℝ)⁻¹
  have hx n : ProbabilityWeights (x n) := by
    have hn' : (0:ℝ) < Fintype.card (X n) := by exact_mod_cast hn n
    exact ⟨fun _ => inv_nonneg.mpr hn'.le,by simp [x,ne_of_gt hn']⟩
  have hupper n : (G n).edgePolynomial (x n) ≤ F :=
    ClockedUnifiedFrames.score_le p β F hmacro hbound (G n) (θ n) (hθ n) (x n) (hx n)
  have heps : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpoly := polynomial_tendsto_of_minimumDegree G (by decide : 1 ≤ 3) hn hupper atTop
    (fun n => ((n:ℝ)+1)⁻¹) heps hmin
  have hlower : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,∀ v,
      3*F-ε ≤ (G n).linkPolynomial (x n) v := by
    intro ε hε
    have he := (tendsto_order.mp heps).2 ε hε
    filter_upwards [he] with n hnε v
    exact (sub_le_sub_left hnε.le _).trans ((hmin n).uniform_link_lower (hn n) v)
  have hframes := ClockedUnifiedFrames.eventually_roleFrames p β F hmacro hbound
    G θ hθ x hx hpoly hlower K
  obtain ⟨n,hnf⟩ := hframes.exists
  exact hbad n (hnf (S n) (hS n))

include hmacro hbound in
theorem vertex_extendable :
    ∃ ζ : ℝ,0 < ζ ∧ ∃ N : ℕ,
      VertexExtendable (freeClass.{u} p β) (canonicalClass p β) (3*F-ζ) N := by
  classical
  obtain ⟨ε,hε,Nf,hframes⟩ := uniform_roleFrames p β F hmacro hbound (p.roleWitnessSize β)
  have hd : 0 < 3*F := by
    have h := p.theta_gt_three_quarters
    unfold Parameters.theta at h
    linarith
  let δ : ℝ := min ε (3*F/2)
  have hδ : 0 < δ := lt_min hε (half_pos hd)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδd : δ ≤ 3*F/2 := min_le_right _ _
  obtain ⟨k,hk⟩ := exists_nat_gt (2/δ)
  let N := max (Nf+1) (k+2)
  refine ⟨δ/2,half_pos hδ,N,?_⟩
  intro V _ _ G hG hN hmin v hcan
  have hNf : Nf ≤ Fintype.card ↥(Finset.univ.erase v : Finset V) := by
    have h := (le_max_left _ _).trans hN
    simp only [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ]
    omega
  have hscale : 1 ≤ (δ/2)*Fintype.card V := by
    have hkN : k ≤ Fintype.card V := by
      have h := (le_max_right _ _).trans hN
      omega
    have hkNR : (k:ℝ) ≤ Fintype.card V := by exact_mod_cast hkN
    have hkδ := (div_lt_iff₀ hδ).mp hk
    have hmul := mul_le_mul_of_nonneg_right hkNR hδ.le
    nlinarith
  have hminOld : MinimumDegree (G.induced (Finset.univ.erase v)) (3*F-δ) := by
    have h := hmin.induced_erase (by decide : 2 ≤ 3)
      (by linarith : 0 ≤ 3*F-δ/2-δ/2) hscale v
    convert h using 1
    ring
  obtain ⟨σ,hσ⟩ := (canonical_iff_presents (p.rootedFamily β) _).mp hcan
  apply p.canonical_of_induced_roleFrames β G v σ hG
  exact hframes _ σ hσ hNf (hminOld.mono (by linarith))

include hmacro hbound in
theorem degree_stable (hglobal : PolynomialBound (freeClass.{u} p β) F) :
    DegreeStable (freeClass.{u} p β) (canonicalClass p β) F := by
  have hpos : 0 < F := by
    have h := p.theta_gt_three_quarters
    unfold Parameters.theta at h
    linarith
  exact degreeStable_of_symmetrized_vertexExtendable (freeClass p β) (canonicalClass p β)
    (by decide) (ClockedDegreeStability.free_homClosed p β)
    (ClockedDegreeStability.canonical_embeddingClosed p β) hpos hglobal
    (ClockedDegreeStability.symmetrized_stable p β F) (vertex_extendable p β F hmacro hbound)

theorem macro_le_density_value :
    p.scalar.macroMaximum ≤ familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6 := by
  have hd := SetFamily.edge_le_density_of_freeLimit (ClockedOrdinaryCompiler.family p β)
    p.baselineProfile (p.baselineProfile_free β)
  rw [p.baselineProfile_edge,ClockedOrdinaryCompiler.density_eq] at hd
  change 6*p.scalar.macroMaximum ≤ _ at hd
  linarith

theorem density_value_pos :
    0 < familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6 := by
  have hmacro := macro_le_density_value p β
  have h := p.theta_gt_three_quarters
  unfold Parameters.theta at h
  linarith

/-- At the actual density, the genuine decorated bound holds on every
input: use the accepting core on halting words and soundness otherwise. -/
theorem decorated_bound_at_density : DecoratedUpperBound.{u} p β
    (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) := by
  by_cases hβ : WordHalts β
  · obtain ⟨v,F,hv,hF,hd,_,_,_,_,_⟩ :=
      ClockedExactDensity.halting_optimizers_exact_density.{u} p β hβ
    rw [hd,mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)]
    exact decorated_bound_of_completed p β (canonicalHistory p β hβ) F hF.le
      (fun b q hq => (hv b).2.2.1 q hq)
  · intro Data _ _ G ho hG hc kind hd z x a hp hpay κ hκ
    exact (ClockedNonhaltingBounds.decorated p β hβ Data G ho hG hc kind hd z x a hp hpay κ hκ).trans
      (macro_le_density_value p β)

theorem polynomial_bound_at_density : PolynomialBound (freeClass.{u} p β)
    (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) := by
  intro V _ _ G hG x hx
  exact ClockedGlobalUpper.ordinary_score_le p β _ (macro_le_density_value p β)
    (decorated_bound_at_density p β) G hG x hx

/-- Unconditional ordinary degree stability for the actual catalogue on
every binary word, at that word's own true Turán density. -/
theorem degree_stable_at_density :
    DegreeStable (freeClass.{u} p β) (canonicalClass p β)
      (familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β)/6) :=
  degree_stable p β _ (macro_le_density_value p β) (decorated_bound_at_density p β)
    (polynomial_bound_at_density p β)

end TuranUniversality.StructuralThree.ClockedUnifiedStability
