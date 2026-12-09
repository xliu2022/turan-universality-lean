module

public import TuranUniversality.StructuralSuspension.NearExtremalEdit
public import TuranUniversality.StructuralSuspension.DataRestriction

@[expose] public section

/-! # Ordinary structural approximation on the actual data vertices

The partition sizes below are literal cardinalities. The inner graph has
exactly the data vertices as its carrier, is homomorphism-free for the
input family, has growing order, and approaches the inner ordinary Turán
density. The complete suspended product is on the original outer carrier.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Partition

universe u v

/-- The finite edit and class-size conclusion of structural suspension. -/
theorem ordinary_structural_approximation
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) (s + 3))
    (hG : ∀ i, familyFree (outputFamily F s) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (V i) : ℝ) ^ (s + 3)) l (𝓝 (optimum F s))) :
    ∃ (H : ∀ i, RGraph (V i) (s + 3)) (θ : ∀ i, V i → Role s),
      (∀ i, (H i).edges ⊆ (G i).edges) ∧
      (∀ i, Presents F (H i) (θ i)) ∧
      (∀ i, familyHomFree F (dataGraph (H i) (θ i))) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (completion (H i) (θ i))) l (𝓝 0) ∧
      (∀ j : Fin s, Tendsto (fun i =>
        ((Finset.univ.filter (fun v => θ i v = .inl j)).card : ℝ) / Fintype.card (V i))
          l (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto (fun i => ((dataSet (θ i)).card : ℝ) / Fintype.card (V i))
        l (𝓝 (3 / (s + 3 : ℝ))) ∧
      Tendsto (fun i => (dataSet (θ i)).card) l atTop ∧
      Tendsto (fun i => 6 * ((dataGraph (H i) (θ i)).edges.card : ℝ) /
        ((dataSet (θ i)).card : ℝ) ^ 3) l (𝓝 (familyTuranDensity F)) := by
  obtain ⟨H, θ, hsub, hθ, _, hedit, hroot, hdata, hinner, _, _⟩ :=
    near_extremal_suspended_product F s hedges hμ₀ hμ G hG hn l hsize hlim
  refine ⟨H, θ, hsub, hθ, fun i => (hθ i).dataGraph_free, hedit, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [rootMass_uniform_eq] using hroot j
  · simpa only [dataMass_uniform_eq] using hdata
  · exact dataSet_size_tendsto θ l hsize (by positivity) hdata
  · have h := hinner.const_mul (6 : ℝ)
    have heq : (6 : ℝ) * (familyTuranDensity F / 6) = familyTuranDensity F := by ring
    rw [heq] at h
    simpa only [dataGraph_polynomial_uniform, mul_div_assoc] using h

end TuranUniversality.StructuralSuspension
