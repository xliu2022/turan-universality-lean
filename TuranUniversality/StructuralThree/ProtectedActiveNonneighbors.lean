module

public import TuranUniversality.StructuralThree.ActiveFirstReduction
public import TuranUniversality.StructuralThree.FiniteCloneLaw

@[expose] public section

/-! # Original exterior nonneighbor mass after protected cloning

For a selected original endpoint `u`, the nonneighbors used by the actual
active-first algorithm have exactly the original exterior nonneighbor mass.
The other original endpoints have zero coarse weight. Consequently averaging
that active-first mass over the endpoint-selection law gives `N_U / a`, where
`N_U` is the weighted count of uncovered endpoint/exterior pairs in the original
presentation. These are finite identities on actual edge sets and weights.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ProtectedActiveNonneighbors

universe u
variable {V : Type u} [DecidableEq V] {r : ℕ}

/-- Original exterior data positions not sharing an actual edge with `u`. -/
noncomputable def exteriorNonneighbors (G : RGraph V r) (D U : Finset V) (u : V) : Finset V := by
  classical
  exact (D \ U).filter (fun v => RandomMerge.PairUncovered G u v)

@[simp] theorem mem_exteriorNonneighbors (G : RGraph V r) (D U : Finset V) (u v : V) :
    v ∈ exteriorNonneighbors G D U u ↔
      v ∈ D ∧ v ∉ U ∧ RandomMerge.PairUncovered G u v := by
  classical
  simp [exteriorNonneighbors, and_assoc]

/-- The original exterior nonneighbor mass `b_u`. No positivity filter is needed. -/
noncomputable def exteriorMass (G : RGraph V r) (D U : Finset V) (x : V → ℝ) (u : V) : ℝ := by
  classical
  exact ∑ v ∈ D \ U, if RandomMerge.PairUncovered G u v then x v else 0

theorem exteriorMass_eq_sum (G : RGraph V r) (D U : Finset V) (x : V → ℝ) (u : V) :
    exteriorMass G D U x u = ∑ v ∈ exteriorNonneighbors G D U u, x v := by
  classical
  simp [exteriorMass, exteriorNonneighbors, Finset.sum_filter]

theorem exteriorMass_nonneg (G : RGraph V r) (D U : Finset V) (x : V → ℝ) (u : V)
    (hx : ∀ v, 0 ≤ x v) : 0 ≤ exteriorMass G D U x u := by
  rw [exteriorMass_eq_sum]
  exact Finset.sum_nonneg (fun v _ => hx v)

/-- The weighted original endpoint/exterior nonadjacency count `N_U`. -/
noncomputable def weightedNonadjacency (G : RGraph V r) (D U : Finset V) (x : V → ℝ) : ℝ :=
  ∑ u ∈ U, x u * exteriorMass G D U x u

theorem weightedNonadjacency_nonneg (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) : 0 ≤ weightedNonadjacency G D U x :=
  Finset.sum_nonneg (fun u _ => mul_nonneg (hx u) (exteriorMass_nonneg G D U x u hx))

/-- Endpoint sampling converts the original weighted pair count to the mean
exterior mass seen by the sampled endpoint. -/
theorem endpointLaw_expected_exteriorMass (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < RandomClone.mass x U) :
    (RandomClone.endpointLaw x U hx hm).expect (exteriorMass G D U x) =
      weightedNonadjacency G D U x / RandomClone.mass x U := by
  rw [RandomClone.endpointLaw_expect, weightedNonadjacency, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem mass_mul_endpointLaw_expected_exteriorMass
    (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < RandomClone.mass x U) :
    RandomClone.mass x U *
      (RandomClone.endpointLaw x U hx hm).expect (exteriorMass G D U x) =
        weightedNonadjacency G D U x := by
  rw [endpointLaw_expected_exteriorMass G D U x hx hm]
  field_simp

/-- The canonical active-first neighbor list after pooling consists exactly of
the positive original exterior nonneighbors. -/
theorem nonneighbors_pool_eq (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (u : V) (hu : u ∈ U) :
    ActiveFirstReduction.nonneighbors G D u (RandomClone.weights x U u) =
      (exteriorNonneighbors G D U u).filter (fun v => 0 < x v) := by
  classical
  ext v
  by_cases hvU : v ∈ U
  · by_cases hvu : v = u
    · subst v
      simp [hu]
    · simp [RandomClone.weights, hvU, hvu]
  · have hvu : v ≠ u := fun h => hvU (h ▸ hu)
    simp only [ActiveFirstReduction.mem_nonneighbors, Finset.mem_filter,
      mem_exteriorNonneighbors, RandomClone.weights, ite_eq_right hvU, hvu]
    tauto

/-- The mass consumed by the actual active-first phase is precisely `b_u`
in the original presentation. -/
theorem nonneighbor_mass_pool (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (u : V) (hu : u ∈ U) (hx : ∀ v, 0 ≤ x v) :
    (∑ v ∈ ActiveFirstReduction.nonneighbors G D u (RandomClone.weights x U u),
      RandomClone.weights x U u v) = exteriorMass G D U x u := by
  classical
  rw [nonneighbors_pool_eq G D U x u hu, exteriorMass_eq_sum]
  calc
    _ = ∑ v ∈ (exteriorNonneighbors G D U u).filter (fun v => 0 < x v), x v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact RandomClone.weights_outside x U u v
        ((mem_exteriorNonneighbors G D U u v).mp (Finset.mem_filter.mp hv).1).2.1
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hvnot
      have hnpos : ¬ 0 < x v := fun h => hvnot (Finset.mem_filter.mpr ⟨hv, h⟩)
      exact le_antisymm (not_lt.mp hnpos) (hx v)

/-- A direct identity for the canonical nonneighbor mass used by the composed
finite cloning and active-first process. -/
theorem endpointLaw_expected_active_nonneighbor_mass
    (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hm : 0 < RandomClone.mass x U) :
    (RandomClone.endpointLaw x U (fun v _ => hx v) hm).expect
        (fun u => ∑ v ∈ ActiveFirstReduction.nonneighbors G D u (RandomClone.weights x U u),
          RandomClone.weights x U u v) =
      weightedNonadjacency G D U x / RandomClone.mass x U := by
  calc
    _ = (RandomClone.endpointLaw x U (fun v _ => hx v) hm).expect (exteriorMass G D U x) := by
      apply FiniteLaw.expect_congr
      apply (RandomClone.endpointLaw_all x U (fun v _ => hx v) hm).imp
      intro u hu
      exact nonneighbor_mass_pool G D U x u hu.1 hx
    _ = _ := endpointLaw_expected_exteriorMass G D U x (fun v _ => hx v) hm

theorem weightedNonadjacency_eq_zero_iff (G : RGraph V r) (D U : Finset V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) :
    weightedNonadjacency G D U x = 0 ↔
      ∀ u ∈ U, 0 < x u → exteriorMass G D U x u = 0 := by
  have hterm : ∀ u ∈ U, 0 ≤ x u * exteriorMass G D U x u :=
    fun u _ => mul_nonneg (hx u) (exteriorMass_nonneg G D U x u hx)
  constructor
  · intro hzero u hu hxu
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero u hu
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hxu)
  · intro hzero
    apply Finset.sum_eq_zero
    intro u hu
    by_cases hxu : 0 < x u
    · rw [hzero u hu hxu, mul_zero]
    · have hz : x u = 0 := le_antisymm (not_lt.mp hxu) (hx u)
      rw [hz, zero_mul]

end TuranUniversality.StructuralThree.ProtectedActiveNonneighbors
