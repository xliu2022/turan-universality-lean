module

public import TuranUniversality.StructuralThree.RootedCanonicalFamily
public import TuranUniversality.Density.DegenerateFamily

@[expose] public section

/-! # Exact ordinary density of the actual canonical finite family

The finite forbidden family is the computed bounded list of noncanonical
graphs. Actual weight compression puts the positive support of every free
graph into the legal partial-rooted base class. Conversely every legal base
graph avoids the output family homomorphically, so its rational blowups give
the ordinary density lower bound.

The resulting identity needs no supplied extremal value and no assumption
that the rooted list permits all edgeless graphs. If the output contains an
edgeless obstruction, the repository's ordinary density convention gives
zero, and the same identity still holds.
-/

namespace TuranUniversality.StructuralThree.RootedCanonicalDensity

open PartialRootedPresentations RootedCanonicalClass RootedOrdinaryLagrangian

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype V] [DecidableEq V]

/-- Ordinary homomorphisms push the weights into a genuine legal base,
so canonical graphs have the same upper supremum as the base class. -/
theorem canonical_polynomial_le (F : Finset (RootedGraphPatterns.Packed Roots))
    (G : RGraph V 3) (hG : Canonical F G) (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ classLagrangian F := by
  obtain ⟨D, hD, f, hf⟩ := hG
  exact (G.edgePolynomial_le_pushforward D.2 f hf x hx.1).trans
    (polynomial_le_classLagrangian F D.2 hD (Density.pushforwardWeight f x)
      (Density.pushforwardWeight_probability f x hx))

/-- Pair-covered positive support admits an actual legal partial rooting. -/
theorem admits_support_of_coversWeightSupport
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G)
    (x : V → ℝ) (hcover : G.CoversWeightSupport x) :
    Admits F (G.supportGraph x) := by
  classical
  exact RootedCanonicalFamily.admits_of_pairCovered_free F M hM (G.supportGraph x)
    (RootedCanonicalFamily.free_of_hom F M _ G (G.supportGraph_isHom x) hfree)
    (hcover.support_covers_pairs G x)

/-- The actual finite compression produces a legal support and does not
decrease the original graph's weighted polynomial. -/
theorem exists_admissible_compression
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    ∃ y : V → ℝ, ProbabilityWeights y ∧ G.edgePolynomial x ≤ G.edgePolynomial y ∧
      G.CoversWeightSupport y ∧ Admits F (G.supportGraph y) := by
  classical
  obtain ⟨y, hy, hxy, hcover⟩ := G.exists_compressed_weights x hx
  exact ⟨y, hy, hxy, hcover,
    admits_support_of_coversWeightSupport F M hM G hfree y hcover⟩

/-- Uniform upper bound for every ordinary output-free weighted graph,
not only for members of the canonical class. -/
theorem free_polynomial_le (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤ classLagrangian F := by
  classical
  obtain ⟨y, hy, hxy, _, hlegal⟩ := exists_admissible_compression F M hM G hfree x hx
  have hb := polynomial_le_classLagrangian F (G.supportGraph y) hlegal
    (fun v => y v.val) (support_probability y hy)
  rw [G.supportGraph_polynomial] at hb
  exact hxy.trans hb

theorem free_lagrangian_le (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G) :
    G.lagrangian ≤ 6 * classLagrangian F := by
  apply (G.lagrangian_le_iff (b := 6 * classLagrangian F)
    (mul_nonneg (by norm_num) (classLagrangian_nonneg F))).mpr
  intro x hx
  change 6 * G.edgePolynomial x ≤ 6 * classLagrangian F
  exact mul_le_mul_of_nonneg_left (free_polynomial_le F M hM G hfree x hx) (by norm_num)

/-- Every cutoff admits the density lower bound from actual legal bases. -/
theorem density_lower (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ) :
    6 * classLagrangian F ≤ familyTuranDensity (RootedCanonicalFamily.family F M) := by
  have h : classLagrangian F ≤
      familyTuranDensity (RootedCanonicalFamily.family F M) / 6 := by
    apply classLagrangian_le_of_bound F _
      (div_nonneg (familyTuranDensity_nonneg _) (by norm_num))
    intro n G x hG hx
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr
    have hl := familyTuranDensity_lower_of_homFree (RootedCanonicalFamily.family F M)
      G (RootedCanonicalFamily.canonical_familyHomFree F M G (Canonical.of_admits hG)) x hx
    simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num, mul_comm] using hl
  simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h

/-- The proof explicitly includes a supplied list whose output has an
edgeless forbidden member; no nondegeneracy premise is hidden. -/
theorem density_upper (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M) :
    familyTuranDensity (RootedCanonicalFamily.family F M) ≤ 6 * classLagrangian F := by
  classical
  by_cases hedges : ∀ A ∈ RootedCanonicalFamily.family F M, A.2.edges.Nonempty
  · apply familyTuranDensity_upper_of_weighted_free (RootedCanonicalFamily.family F M) hedges
    intro n G x hfree hx
    change 6 * G.edgePolynomial x ≤ 6 * classLagrangian F
    exact mul_le_mul_of_nonneg_left (free_polynomial_le F M hM G hfree x hx) (by norm_num)
  · rw [familyTuranDensity_eq_zero_of_not_nonempty _ hedges]
    exact mul_nonneg (by norm_num) (classLagrangian_nonneg F)

/-- The actual computed ordinary forbidden family has exactly six times
the weighted supremum of the supplied partial-rooted base class. -/
theorem density_eq (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M) :
    familyTuranDensity (RootedCanonicalFamily.family F M) = 6 * classLagrangian F :=
  le_antisymm (density_upper F M hM) (density_lower F M)

theorem density_cutoff_eq (F : Finset (RootedGraphPatterns.Packed Roots)) :
    familyTuranDensity (RootedCanonicalFamily.family F (RootedCanonicalFamily.cutoff F)) =
      6 * classLagrangian F :=
  density_eq F _ le_rfl

/-- Increasing the cutoff after the proved threshold leaves density unchanged. -/
theorem density_independent_cutoff (F : Finset (RootedGraphPatterns.Packed Roots))
    (M N : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M)
    (hN : RootedCanonicalFamily.cutoff F ≤ N) :
    familyTuranDensity (RootedCanonicalFamily.family F M) =
      familyTuranDensity (RootedCanonicalFamily.family F N) := by
  rw [density_eq F M hM, density_eq F N hN]

/-- Ordinary density exceeds a nonnegative target exactly when an actual
finite legal weighted model exceeds its corresponding unnormalized target. -/
theorem lt_density_iff (F : Finset (RootedGraphPatterns.Packed Roots))
    (M : ℕ) (hM : RootedCanonicalFamily.cutoff F ≤ M) (b : ℝ) (hb : 0 ≤ b) :
    6 * b < familyTuranDensity (RootedCanonicalFamily.family F M) ↔
      ∃ (n : ℕ) (G : RGraph (Fin n) 3) (x : Fin n → ℝ),
        Admits F G ∧ ProbabilityWeights x ∧ b < G.edgePolynomial x := by
  rw [density_eq F M hM, ← lt_classLagrangian_iff F b hb]
  constructor <;> intro h <;> linarith

/-- The optimizer used in the manuscript has genuinely admissible
pair-covered positive support. -/
theorem minimumSupportMaximizer_support
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G) (x : V → ℝ)
    (hx : PairTransfer.MinimumSupportMaximizer G x) :
    Admits F (G.supportGraph x) ∧ (G.supportGraph x).CoversPairs := by
  have hc := PairTransfer.minimumSupportMaximizer_covers G x hx
  exact ⟨admits_support_of_coversWeightSupport F M hM G hfree x hc,
    hc.support_covers_pairs G x⟩

theorem exists_admissible_lagrangian_support [Nonempty V]
    (F : Finset (RootedGraphPatterns.Packed Roots)) (M : ℕ)
    (hM : RootedCanonicalFamily.cutoff F ≤ M) (G : RGraph V 3)
    (hfree : familyFree (RootedCanonicalFamily.family F M) G) :
    ∃ x : V → ℝ, ProbabilityWeights x ∧ 6 * G.edgePolynomial x = G.lagrangian ∧
      Admits F (G.supportGraph x) ∧ (G.supportGraph x).CoversPairs := by
  obtain ⟨x, hx⟩ := PairTransfer.exists_minimumSupportMaximizer G
  have hs := minimumSupportMaximizer_support F M hM G hfree x hx
  exact ⟨x, hx.1, hx.2.1, hs⟩

end TuranUniversality.StructuralThree.RootedCanonicalDensity
