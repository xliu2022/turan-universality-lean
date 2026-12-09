module

public import TuranUniversality.StructuralThree.DecoratedMerge

@[expose] public section

/-! # Finite random reduction of an actual decorated graph

Only pairs in the specified data set may be merged. Each step removes one
positive data coordinate. The finite probability tree ends with pair-covered
positive data support, fixes every exterior coordinate, preserves all
coordinate means and the actual outer polynomial, and increases the expected
score of the fixed decoration. No guarded legality assumption is hidden in
the terminal condition.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.FiniteDecoratedReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

open RandomMerge

noncomputable def support (U : Finset V) (x : V → ℝ) : Finset V :=
  U ∩ positiveSupport x

@[simp] theorem mem_support (U : Finset V) (x : V → ℝ) (v : V) :
    v ∈ support U x ↔ v ∈ U ∧ 0 < x v := by simp [support]

theorem support_weights (U : Finset V) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (ha : 0 < x a) (hb : 0 ≤ x b) :
    support U (weights x a b) = (support U x).erase b := by
  rw [support, positiveSupport_weights x a b hab ha hb]
  ext v
  simp [support]
  tauto

theorem support_card_weights (U : Finset V) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (ha : 0 < x a) (hb : 0 < x b) (hbU : b ∈ U) :
    (support U (weights x a b)).card = (support U x).card - 1 := by
  rw [support_weights U x a b hab ha hb.le,
    Finset.card_erase_of_mem ((mem_support U x b).mpr ⟨hbU, hb⟩)]

theorem support_card_lt (U : Finset V) (x : V → ℝ) (a b : V)
    (hab : a ≠ b) (ha : 0 < x a) (hb : 0 < x b) (hbU : b ∈ U) :
    (support U (weights x a b)).card < (support U x).card := by
  rw [support_weights U x a b hab ha hb.le]
  exact Finset.card_erase_lt_of_mem ((mem_support U x b).mpr ⟨hbU, hb⟩)

def Reduced (G : RGraph V r) (U : Finset V) (x : V → ℝ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, 0 < x a → 0 < x b → a ≠ b →
    ∃ e ∈ G.edges, a ∈ e ∧ b ∈ e

omit [Fintype V] in
theorem exists_uncovered_of_not_reduced (G : RGraph V r) (U : Finset V)
    (x : V → ℝ) (h : ¬ Reduced G U x) :
    ∃ a ∈ U, ∃ b ∈ U, 0 < x a ∧ 0 < x b ∧ a ≠ b ∧ PairUncovered G a b := by
  classical
  simp only [Reduced, not_forall, not_exists, not_and] at h
  obtain ⟨a, haU, b, hbU, ha, hb, hab, hun⟩ := h
  exact ⟨a, haU, b, hbU, ha, hb, hab, fun e he hab => hun e he hab.1 hab.2⟩

/-- All output guarantees concern the actual graph and actual weights. -/
structure Certificate (G : RGraph V r) (U : Finset V) (c : V) (κ : ℝ)
    (x : V → ℝ) where
  law : FiniteLaw (V → ℝ)
  probability : law.All ProbabilityWeights
  reduced : law.All (Reduced G U)
  outside : law.All (fun y => ∀ v ∉ U, y v = x v)
  support_subset : law.All (fun y => positiveSupport y ⊆ positiveSupport x)
  mean_coordinate : ∀ v, law.expect (fun y => y v) = x v
  mean_outer : law.expect G.edgePolynomial = G.edgePolynomial x
  mean_score : DecoratedMerge.score G c κ x ≤ law.expect (DecoratedMerge.score G c κ)
  depth_bound : law.depth ≤ (support U x).card - 1

/-- There is a finite, explicitly mass-proportional reduction. Its maximal
number of merges is at most the initial positive data support size minus one. -/
theorem exists_certificate (G : RGraph V r) (U : Finset V) (c : V) {κ : ℝ}
    (hκ : 0 ≤ κ) (x : V → ℝ) (hx : ProbabilityWeights x) :
    Nonempty (Certificate G U c κ x) := by
  classical
  generalize hn : (support U x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hred : Reduced G U x
    · exact ⟨{
        law := .pure x
        probability := hx
        reduced := hred
        outside := fun _ _ => rfl
        support_subset := Finset.Subset.refl _
        mean_coordinate := fun _ => rfl
        mean_outer := rfl
        mean_score := le_rfl
        depth_bound := Nat.zero_le _ }⟩
    · obtain ⟨a, haU, b, hbU, ha, hb, hab, hun⟩ :=
        exists_uncovered_of_not_reduced G U x hred
      have hca := support_card_lt U x a b hab ha hb hbU
      have hcb := support_card_lt U x b a hab.symm hb ha haU
      obtain ⟨A⟩ := ih (support U (weights x a b)).card (by omega)
        (weights x a b) (probabilityWeights x a b hab hx) rfl
      obtain ⟨B⟩ := ih (support U (weights x b a)).card (by omega)
        (weights x b a) (probabilityWeights x b a hab.symm hx) rfl
      let p := x a / (x a + x b)
      have hp : 0 ≤ p := RandomMergeArithmetic.probability_nonneg ha.le hb.le
      have hp1 : p ≤ 1 := RandomMergeArithmetic.probability_le_one hb.le (add_pos ha hb)
      have hs : x a + x b ≠ 0 := ne_of_gt (add_pos ha hb)
      refine ⟨{
        law := .mix p hp hp1 A.law B.law
        probability := ⟨A.probability, B.probability⟩
        reduced := ⟨A.reduced, B.reduced⟩
        outside := ?_
        support_subset := ?_
        mean_coordinate := ?_
        mean_outer := ?_
        mean_score := ?_
        depth_bound := ?_ }⟩
      · constructor
        · apply A.outside.imp
          intro y hy v hv
          rw [hy v hv, weights_of_ne x a b v (fun h => hv (h ▸ haU))
            (fun h => hv (h ▸ hbU))]
        · apply B.outside.imp
          intro y hy v hv
          rw [hy v hv, weights_of_ne x b a v (fun h => hv (h ▸ hbU))
            (fun h => hv (h ▸ haU))]
      · constructor
        · apply A.support_subset.imp
          intro y hy
          apply hy.trans
          rw [positiveSupport_weights x a b hab ha hb.le]
          exact Finset.erase_subset _ _
        · apply B.support_subset.imp
          intro y hy
          apply hy.trans
          rw [positiveSupport_weights x b a hab.symm hb ha.le]
          exact Finset.erase_subset _ _
      · intro v
        rw [FiniteLaw.expect_mix, A.mean_coordinate, B.mean_coordinate]
        exact expected_coordinate x a b hab hs v
      · rw [FiniteLaw.expect_mix, A.mean_outer, B.mean_outer]
        exact expected_edgePolynomial G x a b hab hs hun
      · rw [FiniteLaw.expect_mix]
        exact (DecoratedMerge.score_le_expected_score G x a b c hx.1 hκ hab hs hun).trans
          (add_le_add (mul_le_mul_of_nonneg_left A.mean_score hp)
            (mul_le_mul_of_nonneg_left B.mean_score (sub_nonneg.mpr hp1)))
      · rw [FiniteLaw.depth_mix]
        have hA := A.depth_bound
        have hB := B.depth_bound
        rw [support_card_weights U x a b hab ha hb hbU] at hA
        rw [support_card_weights U x b a hab.symm hb ha haU] at hB
        have htwo : 2 ≤ (support U x).card := by
          have hsub : ({a, b} : Finset V) ⊆ support U x := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact (mem_support U x _).mpr ⟨haU, ha⟩
            · exact (mem_support U x _).mpr ⟨hbU, hb⟩
          simpa [hab] using Finset.card_le_card hsub
        omega

namespace Certificate

variable {G : RGraph V r} {U : Finset V} {c : V} {κ : ℝ} {x : V → ℝ}

theorem mean_category (C : Certificate G U c κ x) (A : Finset V) :
    C.law.expect (fun y => ∑ v ∈ A, y v) = ∑ v ∈ A, x v := by
  rw [FiniteLaw.expect_sum]
  exact Finset.sum_congr rfl (fun v _ => C.mean_coordinate v)

theorem mean_linear_statistic (C : Certificate G U c κ x) (f : V → ℝ) :
    C.law.expect (fun y => ∑ v, f v * y v) = ∑ v, f v * x v := by
  rw [FiniteLaw.expect_sum]
  simp_rw [FiniteLaw.expect_smul, C.mean_coordinate]

theorem zero_stays_zero (C : Certificate G U c κ x) {v : V} (hv : x v = 0) :
    C.law.All (fun y => y v = 0) := by
  apply (C.probability.and C.support_subset).imp
  intro y hy
  apply le_antisymm _ (hy.1.1 v)
  by_contra h
  have hp : v ∈ positiveSupport y := (mem_positiveSupport y v).mpr (lt_of_not_ge h)
  have hxp := (mem_positiveSupport x v).mp (hy.2 hp)
  simp [hv] at hxp

/-- Some actual reduced outcome has score at least the original score. -/
theorem exists_reduced_ge (C : Certificate G U c κ x) :
    ∃ y, ProbabilityWeights y ∧ Reduced G U y ∧
      (∀ v ∉ U, y v = x v) ∧
      DecoratedMerge.score G c κ x ≤ DecoratedMerge.score G c κ y := by
  obtain ⟨y, hy, hscore⟩ := C.law.exists_leaf_ge_expect (DecoratedMerge.score G c κ)
  exact ⟨y, C.probability.of_leaf hy, C.reduced.of_leaf hy,
    C.outside.of_leaf hy, C.mean_score.trans hscore⟩

end Certificate
end TuranUniversality.StructuralThree.FiniteDecoratedReduction
