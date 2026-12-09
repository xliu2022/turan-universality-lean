module

public import TuranUniversality.StructuralSuspension.Partition
public import TuranUniversality.StructuralSuspension.FiniteWeightCoupling
public import TuranUniversality.Density.FamilyLower

/-!
# The actual masses of a canonical suspension partition

All coordinates here are computed from the specified partition and the
original vertex weighting.  Collapsing root classes gives their summed
masses; each data vertex retains exactly its own weight.  Positive total
data mass gives an actual normalized weighting of the projected three-graph.

The completion polynomial factors exactly through these coordinates.  Zero
data mass is treated separately, so positivity of the original polynomial
forces the normalization to be valid.  Homomorphism-freeness of the actual
projected graph gives the inner and completed polynomial caps through the
existing finite-family Turán-density lower bound.
-/

@[expose] public section

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension.Partition

open Density RGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {s : ℕ}

/-- The sum of the original weights in one actual root class. -/
noncomputable def rootMass (θ : V → Role s) (x : V → ℝ) (i : Fin s) : ℝ :=
  pushforwardWeight (collapse θ) x (Sum.inl i)

/-- The data coordinate of the actual collapsed weight. -/
noncomputable def dataWeight (θ : V → Role s) (x : V → ℝ) (v : V) : ℝ :=
  pushforwardWeight (collapse θ) x (Sum.inr v)

/-- Total original mass in the specified data class. -/
noncomputable def dataMass (θ : V → Role s) (x : V → ℝ) : ℝ :=
  ∑ v, dataWeight θ x v

/-- Normalization of the actual data weights.  Probability claims below
explicitly require positive total data mass. -/
noncomputable def normalizedDataWeight (θ : V → Role s) (x : V → ℝ) (v : V) : ℝ :=
  dataWeight θ x v / dataMass θ x

private theorem pushforward_collapse_eq_sum (θ : V → Role s) (x : V → ℝ)
    (w : Fin s ⊕ V) :
    pushforwardWeight (collapse θ) x w =
      ∑ v, if collapse θ v = w then x v else 0 := by
  classical
  unfold pushforwardWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v => collapse θ v = w))
    (by intro v; simp)]
  rw [Finset.sum_filter]

theorem rootMass_eq_sum (θ : V → Role s) (x : V → ℝ) (i : Fin s) :
    rootMass θ x i = ∑ v, if θ v = Sum.inl i then x v else 0 := by
  rw [rootMass, pushforward_collapse_eq_sum]
  simp only [collapse_eq_inl]

/-- Data vertices are not merged with any other vertex by the collapse. -/
theorem dataWeight_eq (θ : V → Role s) (x : V → ℝ) (v : V) :
    dataWeight θ x v = if θ v = Sum.inr () then x v else 0 := by
  classical
  rw [dataWeight, pushforward_collapse_eq_sum, Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    simp [huv]
  · intro hnot
    exact (hnot (Finset.mem_univ v)).elim

theorem dataMass_eq_sum (θ : V → Role s) (x : V → ℝ) :
    dataMass θ x = ∑ v, if θ v = Sum.inr () then x v else 0 := by
  simp only [dataMass, dataWeight_eq]

theorem rootMass_nonneg (θ : V → Role s) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (i : Fin s) : 0 ≤ rootMass θ x i :=
  pushforwardWeight_nonneg (collapse θ) x hx (Sum.inl i)

theorem dataWeight_nonneg (θ : V → Role s) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (v : V) : 0 ≤ dataWeight θ x v :=
  pushforwardWeight_nonneg (collapse θ) x hx (Sum.inr v)

theorem dataMass_nonneg (θ : V → Role s) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    0 ≤ dataMass θ x :=
  Finset.sum_nonneg (fun v _ => dataWeight_nonneg θ x hx v)

theorem dataMass_add_rootMass (θ : V → Role s) (x : V → ℝ)
    (hx : ProbabilityWeights x) : dataMass θ x + ∑ i, rootMass θ x i = 1 := by
  have h := (pushforwardWeight_probability (collapse θ) x hx).2
  rw [Fintype.sum_sum_type] at h
  change (∑ i, rootMass θ x i) + dataMass θ x = 1 at h
  linarith

theorem dataMass_le_one (θ : V → Role s) (x : V → ℝ)
    (hx : ProbabilityWeights x) : dataMass θ x ≤ 1 := by
  have hsum := dataMass_add_rootMass θ x hx
  have hnonneg : 0 ≤ ∑ i, rootMass θ x i :=
    Finset.sum_nonneg (fun i _ => rootMass_nonneg θ x hx.1 i)
  linarith

theorem normalizedDataWeight_probability (θ : V → Role s) (x : V → ℝ)
    (hx : ProbabilityWeights x) (ht : 0 < dataMass θ x) :
    ProbabilityWeights (normalizedDataWeight θ x) := by
  constructor
  · intro v
    exact div_nonneg (dataWeight_nonneg θ x hx.1 v) ht.le
  · unfold normalizedDataWeight
    rw [← Finset.sum_div]
    exact div_self ht.ne'

/-- This is a decomposition of the actual pushforward, not an independent
choice of root masses or inner weighting. -/
theorem pushforward_eq_massWeights (θ : V → Role s) (x : V → ℝ)
    (ht : dataMass θ x ≠ 0) :
    pushforwardWeight (collapse θ) x =
      massWeights s (rootMass θ x) (dataMass θ x) (normalizedDataWeight θ x) := by
  funext a
  cases a with
  | inl i => rfl
  | inr v =>
    change dataWeight θ x v = dataMass θ x * (dataWeight θ x v / dataMass θ x)
    field_simp

/-- Unnormalized factorization, also valid when the data mass vanishes
or the original weights are signed. -/
theorem completion_polynomial (G : RGraph V (s + 3)) (θ : V → Role s)
    (x : V → ℝ) :
    (completion G θ).edgePolynomial x =
      (∏ i, rootMass θ x i) * (projected G θ).edgePolynomial (dataWeight θ x) := by
  have hpush : pushforwardWeight (collapse θ) x = Sum.elim (rootMass θ x) (dataWeight θ x) := by
    funext a
    cases a <;> rfl
  rw [completion, edgePolynomial_inverseImage, hpush, suspension_polynomial]

theorem completion_polynomial_normalized (G : RGraph V (s + 3)) (θ : V → Role s)
    (x : V → ℝ) (ht : dataMass θ x ≠ 0) :
    (completion G θ).edgePolynomial x =
      dataMass θ x ^ 3 * (∏ i, rootMass θ x i) *
        (projected G θ).edgePolynomial (normalizedDataWeight θ x) := by
  rw [completion, edgePolynomial_inverseImage, pushforward_eq_massWeights θ x ht,
    massWeights, suspension_polynomial, edgePolynomial_scale]
  ring

theorem polynomial_le_completion (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    G.edgePolynomial x ≤ (completion G θ).edgePolynomial x :=
  G.edgePolynomial_mono (completion G θ) (subset_completion G θ hhom) hx

theorem Presents.poly_le_completion {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    G.edgePolynomial x ≤ (Partition.completion G θ).edgePolynomial x :=
  polynomial_le_completion G θ h.hom x hx

theorem polynomial_le_mass_factor (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (ht : dataMass θ x ≠ 0) :
    G.edgePolynomial x ≤
      dataMass θ x ^ 3 * (∏ i, rootMass θ x i) *
        (projected G θ).edgePolynomial (normalizedDataWeight θ x) := by
  rw [← completion_polynomial_normalized G θ x ht]
  exact polynomial_le_completion G θ hhom x hx

theorem dataWeight_eq_zero_of_dataMass_eq_zero (θ : V → Role s) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (ht : dataMass θ x = 0) (v : V) : dataWeight θ x v = 0 := by
  have hle : dataWeight θ x v ≤ dataMass θ x :=
    Finset.single_le_sum (fun w _ => dataWeight_nonneg θ x hx w) (Finset.mem_univ v)
  exact le_antisymm (by simpa only [ht] using hle) (dataWeight_nonneg θ x hx v)

theorem completion_polynomial_eq_zero_of_dataMass_eq_zero
    (G : RGraph V (s + 3)) (θ : V → Role s) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (ht : dataMass θ x = 0) :
    (completion G θ).edgePolynomial x = 0 := by
  have hz : dataWeight θ x = fun _ => 0 :=
    funext (dataWeight_eq_zero_of_dataMass_eq_zero θ x hx ht)
  rw [completion_polynomial, hz, edgePolynomial_uniform]
  norm_num

/-- Normalization is the zero vector at zero total data mass. -/
theorem normalizedDataWeight_eq_zero_of_dataMass_eq_zero
    (θ : V → Role s) (x : V → ℝ) (ht : dataMass θ x = 0) :
    normalizedDataWeight θ x = fun _ => 0 := by
  funext v
  simp only [normalizedDataWeight, ht, div_zero]

/-- The normalized factor identity remains valid at zero data mass for
nonnegative original weights; no all-time positivity assumption is needed. -/
theorem completion_polynomial_normalized_of_nonneg
    (G : RGraph V (s + 3)) (θ : V → Role s) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    (completion G θ).edgePolynomial x =
      dataMass θ x ^ 3 * (∏ i, rootMass θ x i) *
        (projected G θ).edgePolynomial (normalizedDataWeight θ x) := by
  by_cases ht : dataMass θ x = 0
  · rw [completion_polynomial_eq_zero_of_dataMass_eq_zero G θ x hx ht, ht]
    simp
  · exact completion_polynomial_normalized G θ x ht

theorem dataMass_pos_of_polynomial_pos (G : RGraph V (s + 3)) (θ : V → Role s)
    (hhom : G.IsHom ((projected G θ).suspension s) (collapse θ))
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hpos : 0 < G.edgePolynomial x) :
    0 < dataMass θ x := by
  by_contra hnot
  have ht : dataMass θ x = 0 :=
    le_antisymm (le_of_not_gt hnot) (dataMass_nonneg θ x hx)
  have hle := polynomial_le_completion G θ hhom x hx
  rw [completion_polynomial_eq_zero_of_dataMass_eq_zero G θ x hx ht] at hle
  exact (not_le_of_gt hpos) hle

/-- The inner cap comes from homomorphism-freeness of the actual projection. -/
theorem normalizedDataWeight_inner_cap (G : RGraph V (s + 3)) (θ : V → Role s)
    {F : Finset (FiniteGraph 3)} (hfree : familyHomFree F (projected G θ))
    (x : V → ℝ) (hx : ProbabilityWeights x) (ht : 0 < dataMass θ x) :
    6 * (projected G θ).edgePolynomial (normalizedDataWeight θ x) ≤ familyTuranDensity F := by
  simpa [Nat.factorial] using familyTuranDensity_lower_of_homFree F (projected G θ) hfree
    (normalizedDataWeight θ x) (normalizedDataWeight_probability θ x hx ht)

/-- At zero data mass the normalized vector has zero polynomial, so the
same actual inner cap is valid without assuming positive data mass. -/
theorem normalizedDataWeight_inner_cap_all (G : RGraph V (s + 3)) (θ : V → Role s)
    {F : Finset (FiniteGraph 3)} (hfree : familyHomFree F (projected G θ))
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    6 * (projected G θ).edgePolynomial (normalizedDataWeight θ x) ≤ familyTuranDensity F := by
  by_cases ht : dataMass θ x = 0
  · rw [normalizedDataWeight_eq_zero_of_dataMass_eq_zero θ x ht, edgePolynomial_uniform]
    simpa using familyTuranDensity_nonneg F
  · exact normalizedDataWeight_inner_cap G θ hfree x hx
      (lt_of_le_of_ne (dataMass_nonneg θ x hx.1) (Ne.symm ht))

/-- A cap at every probability weighting of the actual completion, with no
positivity requirement on its data mass. -/
theorem completion_polynomial_cap (G : RGraph V (s + 3)) (θ : V → Role s)
    {F : Finset (FiniteGraph 3)} (hfree : familyHomFree F (projected G θ))
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    (completion G θ).edgePolynomial x ≤
      27 / (s + 3 : ℝ) ^ (s + 3) * (familyTuranDensity F / 6) := by
  rw [completion, edgePolynomial_inverseImage]
  apply (projected G θ).suspension_polynomial_bound s (familyTuranDensity F / 6)
  · exact div_nonneg (familyTuranDensity_nonneg F) (by norm_num)
  · intro a ha
    have h := familyTuranDensity_lower_of_homFree F (projected G θ) hfree a ha
    norm_num [Nat.factorial] at h
    linarith
  · exact pushforwardWeight_probability (collapse θ) x hx

theorem Presents.completion_polynomial_cap {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    (Partition.completion G θ).edgePolynomial x ≤
      27 / (s + 3 : ℝ) ^ (s + 3) * (familyTuranDensity F / 6) :=
  Partition.completion_polynomial_cap G θ h.free x hx

theorem Presents.polynomial_cap {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    G.edgePolynomial x ≤
      27 / (s + 3 : ℝ) ^ (s + 3) * (familyTuranDensity F / 6) :=
  (h.poly_le_completion x hx.1).trans (h.completion_polynomial_cap x hx)

end TuranUniversality.StructuralSuspension.Partition
