module

public import TuranUniversality.StructuralThree.FiniteLawConstruction
public import TuranUniversality.StructuralThree.RandomClonePolynomial

@[expose] public section

/-! # The finite endpoint-selection law for protected cloning

The selected endpoint is an actual point of positive original weight. Mapping
that law to the pooled weights conserves every coordinate in expectation,
conserves the actual outer edge polynomial, and retains the contribution of
the whole normalized inner decoration. The construction makes no assertion
about closure of a particular forbidden-pattern grammar under copying rows.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.RandomClone

universe u
variable {V : Type u} [DecidableEq V]

/-- Select an actual positive-weight endpoint, proportionally to its weight. -/
noncomputable def endpointLaw (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) : FiniteLaw V :=
  Classical.choose (FiniteLaw.exists_of_finset U (fun u => x u / mass x U)
    (choice_weights_nonneg x U hx) (choice_weights_sum x U (ne_of_gt hm)))

omit [DecidableEq V] in
theorem endpointLaw_all (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (endpointLaw x U hx hm).All (fun u => u ∈ U ∧ 0 < x u) := by
  have h := (Classical.choose_spec (FiniteLaw.exists_of_finset U
    (fun u => x u / mass x U) (choice_weights_nonneg x U hx)
    (choice_weights_sum x U (ne_of_gt hm)))).1
  exact h.imp fun u hu => ⟨hu.1, (div_pos_iff_of_pos_right hm).mp hu.2⟩

omit [DecidableEq V] in
theorem endpointLaw_expect (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) (f : V → ℝ) :
    (endpointLaw x U hx hm).expect f = ∑ u ∈ U, x u / mass x U * f u :=
  (Classical.choose_spec (FiniteLaw.exists_of_finset U
    (fun u => x u / mass x U) (choice_weights_nonneg x U hx)
    (choice_weights_sum x U (ne_of_gt hm)))).2 f

omit [DecidableEq V] in
/-- Every property verified for positive original endpoints holds on the law. -/
theorem endpointLaw_all_of (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) (P : V → Prop)
    (hP : ∀ u ∈ U, 0 < x u → P u) : (endpointLaw x U hx hm).All P :=
  (endpointLaw_all x U hx hm).imp fun u hu => hP u hu.1 hu.2

theorem endpointLaw_expected_coordinate (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) (v : V) :
    (endpointLaw x U hx hm).expect (fun u => weights x U u v) = x v := by
  rw [endpointLaw_expect]
  exact expected_coordinate x U (ne_of_gt hm) v

theorem endpointLaw_expected_category (x : V → ℝ) (U C : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (endpointLaw x U hx hm).expect (fun u => ∑ v ∈ C, weights x U u v) =
      ∑ v ∈ C, x v := by
  rw [endpointLaw_expect]
  exact expected_category_mass x U C (ne_of_gt hm)

theorem endpointLaw_expected_outer {r : ℕ} (G : RGraph V r)
    (x : V → ℝ) (U : Finset V) (hx : ∀ v ∈ U, 0 ≤ x v)
    (hm : 0 < mass x U) (hG : AtMostOne G U) :
    (endpointLaw x U hx hm).expect (fun u => G.edgePolynomial (weights x U u)) =
      G.edgePolynomial x := by
  rw [endpointLaw_expect]
  exact expected_edgePolynomial G x U hG (ne_of_gt hm)

/-- In every branch the selected endpoint carries the whole original inner mass. -/
theorem endpointLaw_all_active_mass (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (endpointLaw x U hx hm).All (fun u => weights x U u u = mass x U) :=
  endpointLaw_all_of x U hx hm _ (fun u hu _ => weights_self x U u hu)

theorem endpointLaw_expected_decorated_score {r : ℕ} (G : RGraph V r)
    (x : V → ℝ) (U : Finset V) (hx : ∀ v ∈ U, 0 ≤ x v)
    (hm : 0 < mass x U) (hG : AtMostOne G U) (κ : ℝ) :
    (endpointLaw x U hx hm).expect
        (fun u => G.edgePolynomial (weights x U u) + κ * (weights x U u u) ^ 3) =
      G.edgePolynomial x + κ * (mass x U) ^ 3 := by
  rw [FiniteLaw.expect_add, endpointLaw_expected_outer G x U hx hm hG]
  congr 1
  calc
    _ = (endpointLaw x U hx hm).expect (fun _ => κ * (mass x U) ^ 3) :=
      FiniteLaw.expect_congr ((endpointLaw_all_active_mass x U hx hm).imp
        (fun _ hu => by rw [hu]))
    _ = _ := FiniteLaw.expect_const _ _

/-- The law of coarse weight vectors obtained by selecting one outer row. -/
noncomputable def poolingLaw (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) : FiniteLaw (V → ℝ) :=
  (endpointLaw x U hx hm).map (weights x U)

theorem poolingLaw_all_of (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) (P : (V → ℝ) → Prop)
    (hP : ∀ u ∈ U, 0 < x u → P (weights x U u)) :
    (poolingLaw x U hx hm).All P := by
  apply (FiniteLaw.all_map _ _ _).mpr
  exact endpointLaw_all_of x U hx hm _ hP

theorem poolingLaw_all_outside (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (poolingLaw x U hx hm).All (fun y => ∀ v ∉ U, y v = x v) := by
  apply poolingLaw_all_of x U hx hm
  intro u _ _ v hv
  exact weights_outside x U u v hv

/-- Every outcome has precisely one possible positive endpoint inside `U`;
the retained endpoint had positive weight before the operation. -/
theorem poolingLaw_all_singleton (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (poolingLaw x U hx hm).All (fun y => ∃ u ∈ U, 0 < x u ∧
      y u = mass x U ∧ ∀ v ∈ U, v ≠ u → y v = 0) := by
  apply poolingLaw_all_of x U hx hm
  intro u hu hxu
  exact ⟨u, hu, hxu, weights_self x U u hu,
    fun v hv hvu => weights_other x U u v hv hvu⟩

theorem poolingLaw_all_mass (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (poolingLaw x U hx hm).All (fun y => mass y U = mass x U) :=
  poolingLaw_all_of x U hx hm _ (fun u hu _ => mass_weights x U u hu)

theorem poolingLaw_all_probability [Fintype V] (x : V → ℝ) (U : Finset V)
    (hx : ProbabilityWeights x) (hm : 0 < mass x U) :
    (poolingLaw x U (fun v _ => hx.1 v) hm).All ProbabilityWeights :=
  poolingLaw_all_of x U (fun v _ => hx.1 v) hm _
    (fun u hu _ => probabilityWeights x U u hu hx)

theorem poolingLaw_expected_coordinate (x : V → ℝ) (U : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) (v : V) :
    (poolingLaw x U hx hm).expect (fun y => y v) = x v := by
  rw [poolingLaw, FiniteLaw.expect_map]
  exact endpointLaw_expected_coordinate x U hx hm v

theorem poolingLaw_expected_category (x : V → ℝ) (U C : Finset V)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hm : 0 < mass x U) :
    (poolingLaw x U hx hm).expect (fun y => ∑ v ∈ C, y v) = ∑ v ∈ C, x v := by
  rw [poolingLaw, FiniteLaw.expect_map]
  exact endpointLaw_expected_category x U C hx hm

theorem poolingLaw_expected_outer {r : ℕ} (G : RGraph V r)
    (x : V → ℝ) (U : Finset V) (hx : ∀ v ∈ U, 0 ≤ x v)
    (hm : 0 < mass x U) (hG : AtMostOne G U) :
    (poolingLaw x U hx hm).expect G.edgePolynomial = G.edgePolynomial x := by
  rw [poolingLaw, FiniteLaw.expect_map]
  exact endpointLaw_expected_outer G x U hx hm hG

theorem poolingLaw_expected_total_score {r : ℕ} (G : RGraph V r)
    (x : V → ℝ) (U : Finset V) (hx : ∀ v ∈ U, 0 ≤ x v)
    (hm : 0 < mass x U) (hG : AtMostOne G U) (κ : ℝ) :
    (poolingLaw x U hx hm).expect
        (fun y => G.edgePolynomial y + κ * (mass y U) ^ 3) =
      G.edgePolynomial x + κ * (mass x U) ^ 3 := by
  rw [poolingLaw, FiniteLaw.expect_map, endpointLaw_expect]
  exact expected_total_score G x U hG (ne_of_gt hm) κ

end TuranUniversality.StructuralThree.RandomClone
