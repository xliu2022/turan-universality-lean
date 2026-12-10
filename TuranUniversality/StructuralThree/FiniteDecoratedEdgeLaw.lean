module

public import TuranUniversality.StructuralThree.FiniteDecoratedReduction

@[expose] public section

/-! # A stronger actual reduction law preserving every outer subgraph

The same uncovered-pair induction is performed once for all subgraphs.
Every edge polynomial supported inside the actual host has exactly its
original expectation. The old certificate is retained as a projection.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.FiniteDecoratedReduction

open RandomMerge

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

structure StrongCertificate (G : RGraph V r) (U : Finset V) (c : V) (κ : ℝ)
    (x : V → ℝ) extends Certificate G U c κ x where
  mean_subgraph : ∀ J : RGraph V r, J.edges ⊆ G.edges →
    law.expect J.edgePolynomial = J.edgePolynomial x

theorem exists_strong_certificate (G : RGraph V r) (U : Finset V) (c : V) {κ : ℝ}
    (hκ : 0 ≤ κ) (x : V → ℝ) (hx : ProbabilityWeights x) :
    Nonempty (StrongCertificate G U c κ x) := by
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
        mean_subgraph := fun _ _ => rfl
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
        mean_subgraph := ?_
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
      · intro J hJ
        rw [FiniteLaw.expect_mix, A.mean_subgraph J hJ, B.mean_subgraph J hJ]
        exact expected_edgePolynomial J x a b hab hs (fun e he => hun e (hJ he))

end TuranUniversality.StructuralThree.FiniteDecoratedReduction
