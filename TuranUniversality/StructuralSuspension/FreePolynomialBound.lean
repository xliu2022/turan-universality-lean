module

public import TuranUniversality.StructuralSuspension.PairCoveredCanonical
public import TuranUniversality.StructuralSuspension.PartitionWeights
public import TuranUniversality.StructuralSuspension.MassConvergence
public import TuranUniversality.Hypergraph.Restriction
public import TuranUniversality.Density.FamilyUpper

@[expose] public section

/-! # Polynomial and density bounds for the actual output-free class

Finite mass transfers produce a probability weighting with pair-covered
induced support and weakly larger polynomial. The support inherits
ordinary output-family freeness, hence has an actual canonical partition.
Its proven suspension bound applies to the restricted original weights.
This yields a cap for every free graph, not only the canonical ones, and
therefore an ordinary finite-family Turán-density upper bound.
-/

namespace TuranUniversality.StructuralSuspension

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {s : ℕ}

theorem Canonical.polynomial_cap {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} (hG : Canonical F G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ MassConvergence.cap s * (familyTuranDensity F / 6) := by
  obtain ⟨θ, hθ⟩ := hG
  exact hθ.polynomial_cap x hx

/-- The actual graph induced by a pair-covered weight support is canonical. -/
theorem canonical_support_of_coversWeightSupport
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3)
      (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (x : V → ℝ) (hcover : G.CoversWeightSupport x) :
    Canonical F (G.supportGraph x) := by
  classical
  exact canonical_of_pairCovered_free F s M hedges hM (G.supportGraph x)
    (canonicalFamily_free_of_hom F s M _ G (G.supportGraph_isHom x) hfree)
    (hcover.support_covers_pairs G x)

/-- Uniform weighted cap for every ordinary-free graph of any finite order. -/
theorem canonicalFamily_free_polynomial_cap
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3)
      (familyObstructionBound (s + 3) F) ≤ M)
    (G : RGraph V (s + 3)) (hfree : familyFree (canonicalFamily F s M) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ MassConvergence.cap s * (familyTuranDensity F / 6) := by
  classical
  obtain ⟨y, hy, hxy, hcover⟩ := G.exists_compressed_weights x hx
  have hcan := canonical_support_of_coversWeightSupport F s M hedges hM G hfree y hcover
  calc
    G.edgePolynomial x ≤ G.edgePolynomial y := hxy
    _ = (G.supportGraph y).edgePolynomial (fun v => y v.val) :=
      (G.supportGraph_polynomial y).symm
    _ ≤ MassConvergence.cap s * (familyTuranDensity F / 6) :=
      hcan.polynomial_cap _ (support_probability y hy)

/-- The exact same cap bounds the ordinary output-family Turán density. -/
theorem canonicalFamily_density_upper
    (F : Finset (FiniteGraph 3)) (s M : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    (hM : Uniformity.extensionBound (s + 3)
      (familyObstructionBound (s + 3) F) ≤ M) :
    familyTuranDensity (canonicalFamily F s M) ≤
      ((s + 3).factorial : ℝ) *
        (MassConvergence.cap s * (familyTuranDensity F / 6)) := by
  apply familyTuranDensity_upper_of_weighted_free (canonicalFamily F s M)
    (fun _ hA => canonicalFamily_has_edges F hedges s M hA)
  intro n G x hfree hx
  exact mul_le_mul_of_nonneg_left
    (canonicalFamily_free_polynomial_cap F s M hedges hM G hfree x hx)
    (Nat.cast_nonneg _)

end TuranUniversality.StructuralSuspension
