module

public import TuranUniversality.StructuralThree.FiniteReductionLaw
public import TuranUniversality.StructuralThree.RandomMergePolynomial
public import TuranUniversality.StructuralThree.RandomMergeArithmetic

@[expose] public section

/-! # An actual finite active-first merge process

Merge the active vertex with each of its specified positive uncovered neighbors.
After the active vertex is erased, stop this phase. If it survives, every such
neighbor has been erased and its mass has been absorbed. The finite law preserves
every coordinate and the actual outer polynomial in expectation. Consequently the
terminal active cubic moment is exactly `a * (a + b)^2`, with `b` the total
specified nonneighbor mass. No pairwise condition among those nonneighbors is used.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ActiveFirstReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

open RandomMerge

/-- All positive data positions uncovered from the active vertex in the actual graph. -/
noncomputable def nonneighbors (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) :
    Finset V := by
  classical
  exact D.filter (fun b => b ≠ c ∧ 0 < x b ∧ PairUncovered G c b)

omit [Fintype V] in
@[simp] theorem mem_nonneighbors (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) (b : V) :
    b ∈ nonneighbors G D c x ↔ b ∈ D ∧ b ≠ c ∧ 0 < x b ∧ PairUncovered G c b := by
  classical
  simp [nonneighbors]

omit [Fintype V] in
theorem nonneighbors_subset (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) :
    nonneighbors G D c x ⊆ D := by
  intro b hb
  exact ((mem_nonneighbors G D c x b).mp hb).1

omit [Fintype V] in
theorem active_not_mem_nonneighbors (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) :
    c ∉ nonneighbors G D c x := by simp

omit [Fintype V] in
theorem nonneighbors_positive (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) :
    ∀ b ∈ nonneighbors G D c x, 0 < x b := by
  intro b hb
  exact ((mem_nonneighbors G D c x b).mp hb).2.2.1

omit [Fintype V] in
theorem nonneighbors_uncovered (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ) :
    ∀ b ∈ nonneighbors G D c x, PairUncovered G c b := by
  intro b hb
  exact ((mem_nonneighbors G D c x b).mp hb).2.2.2

omit [Fintype V] in
/-- Every other positive data position already shares an actual edge with the active vertex. -/
theorem covered_of_not_mem_nonneighbors (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ)
    (b : V) (hb : b ∈ D) (hbc : b ≠ c) (hpos : 0 < x b)
    (hn : b ∉ nonneighbors G D c x) : ∃ e ∈ G.edges, c ∈ e ∧ b ∈ e := by
  classical
  by_contra hcover
  apply hn
  apply (mem_nonneighbors G D c x b).mpr
  exact ⟨hb, hbc, hpos, fun e he hcb => hcover ⟨e, he, hcb⟩⟩

/-- The guarantees of the finite phase, before any exterior-only reduction. -/
structure Certificate (G : RGraph V r) (c : V) (N : Finset V) (x : V → ℝ) where
  law : FiniteLaw (V → ℝ)
  probability : law.All ProbabilityWeights
  support_subset : law.All (fun y => positiveSupport y ⊆ positiveSupport x)
  active : law.All (fun y => y c = 0 ∨ y c = x c + ∑ v ∈ N, x v)
  cleared : law.All (fun y => 0 < y c → ∀ v ∈ N, y v = 0)
  outside : law.All (fun y => ∀ v, v ≠ c → v ∉ N → y v = x v)
  mean_coordinate : ∀ v, law.expect (fun y => y v) = x v
  mean_outer : law.expect G.edgePolynomial = G.edgePolynomial x
  depth_bound : law.depth ≤ N.card

namespace Certificate

variable {G : RGraph V r} {c : V} {N : Finset V} {x : V → ℝ}

theorem zero_stays_zero (C : Certificate G c N x) {v : V} (hv : x v = 0) :
    C.law.All (fun y => y v = 0) := by
  apply (C.probability.and C.support_subset).imp
  intro y hy
  apply le_antisymm _ (hy.1.1 v)
  by_contra h
  have hp : v ∈ positiveSupport y := (mem_positiveSupport y v).mpr (lt_of_not_ge h)
  have hxp := (mem_positiveSupport x v).mp (hy.2 hp)
  simp [hv] at hxp

end Certificate

/-- The active-only phase has at most one merge per specified neighbor. -/
theorem exists_certificate (G : RGraph V r) (c : V) (N : Finset V) (x : V → ℝ)
    (hx : ProbabilityWeights x) (hc : 0 < x c) (hcn : c ∉ N)
    (hN : ∀ v ∈ N, 0 < x v) (hun : ∀ v ∈ N, PairUncovered G c v) :
    Nonempty (Certificate G c N x) := by
  classical
  induction N using Finset.induction_on generalizing x with
  | empty =>
      exact ⟨{
        law := .pure x
        probability := hx
        support_subset := Finset.Subset.refl _
        active := Or.inr (by simp)
        cleared := by simp
        outside := fun _ _ _ => rfl
        mean_coordinate := fun _ => rfl
        mean_outer := rfl
        depth_bound := le_refl 0 }⟩
  | @insert b N hb ih =>
      have hbc : b ≠ c := by
        intro h
        exact hcn (h ▸ Finset.mem_insert_self b N)
      have hcb : c ≠ b := hbc.symm
      have hcN : c ∉ N := fun h => hcn (Finset.mem_insert_of_mem h)
      have hbpos : 0 < x b := hN b (Finset.mem_insert_self b N)
      have hnc (v : V) (hv : v ∈ N) : v ≠ c := fun h => hcN (h ▸ hv)
      have hnb (v : V) (hv : v ∈ N) : v ≠ b := fun h => hb (h ▸ hv)
      have hnewN : ∀ v ∈ N, 0 < weights x c b v := by
        intro v hv
        rw [weights_of_ne x c b v (hnc v hv) (hnb v hv)]
        exact hN v (Finset.mem_insert_of_mem hv)
      have hnewc : 0 < weights x c b c := by
        rw [weights_self]
        exact add_pos hc hbpos
      obtain ⟨A⟩ := ih (weights x c b) (probabilityWeights x c b hcb hx) hnewc hcN hnewN
        (fun v hv => hun v (Finset.mem_insert_of_mem hv))
      have hsumN : (∑ v ∈ N, weights x c b v) = ∑ v ∈ N, x v := by
        exact Finset.sum_congr rfl (fun v hv => weights_of_ne x c b v (hnc v hv) (hnb v hv))
      have hmass : weights x c b c + ∑ v ∈ N, weights x c b v =
          x c + ∑ v ∈ insert b N, x v := by
        rw [weights_self, hsumN, Finset.sum_insert hb]
        ring
      let p := x c / (x c + x b)
      have hp : 0 ≤ p := RandomMergeArithmetic.probability_nonneg hc.le hbpos.le
      have hp1 : p ≤ 1 := RandomMergeArithmetic.probability_le_one hbpos.le (add_pos hc hbpos)
      have hs : x c + x b ≠ 0 := ne_of_gt (add_pos hc hbpos)
      have hkill : weights x b c c = 0 := weights_other x b c hbc
      have hclearedB : A.law.All (fun y => y b = 0) :=
        A.zero_stays_zero (weights_other x c b hcb)
      refine ⟨{
        law := .mix p hp hp1 A.law (.pure (weights x b c))
        probability := ⟨A.probability, probabilityWeights x b c hbc hx⟩
        support_subset := ?_
        active := ?_
        cleared := ?_
        outside := ?_
        mean_coordinate := ?_
        mean_outer := ?_
        depth_bound := ?_ }⟩
      · constructor
        · apply A.support_subset.imp
          intro y hy
          apply hy.trans
          rw [positiveSupport_weights x c b hcb hc hbpos.le]
          exact Finset.erase_subset _ _
        · change positiveSupport (weights x b c) ⊆ positiveSupport x
          rw [positiveSupport_weights x b c hbc hbpos hc.le]
          exact Finset.erase_subset _ _
      · constructor
        · apply A.active.imp
          intro y hy
          exact hy.imp_right (fun h => h.trans hmass)
        · exact Or.inl hkill
      · constructor
        · apply (A.cleared.and hclearedB).imp
          intro y hy hyc v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hy.2
          · exact hy.1 hyc v hv
        · intro hyc
          rw [hkill] at hyc
          exact (lt_irrefl 0 hyc).elim
      · constructor
        · apply A.outside.imp
          intro y hy v hvc hvN
          have hvb : v ≠ b := fun h => hvN (h ▸ Finset.mem_insert_self b N)
          have hvN' : v ∉ N := fun h => hvN (Finset.mem_insert_of_mem h)
          rw [hy v hvc hvN', weights_of_ne x c b v hvc hvb]
        · intro v hvc hvN
          exact weights_of_ne x b c v (fun h => hvN (h ▸ Finset.mem_insert_self b N)) hvc
      · intro v
        rw [FiniteLaw.expect_mix, A.mean_coordinate, FiniteLaw.expect_pure]
        exact expected_coordinate x c b hcb hs v
      · rw [FiniteLaw.expect_mix, A.mean_outer, FiniteLaw.expect_pure]
        exact expected_edgePolynomial G x c b hcb hs (hun b (Finset.mem_insert_self b N))
      · rw [FiniteLaw.depth_mix, FiniteLaw.depth_pure, Finset.card_insert_of_notMem hb]
        have hdepth := A.depth_bound
        omega

/-- No choice of a neighbor list is required: all positive uncovered data positions
can be selected from the actual edge set. -/
theorem exists_canonical_certificate (G : RGraph V r) (D : Finset V) (c : V) (x : V → ℝ)
    (hx : ProbabilityWeights x) (hc : 0 < x c) :
    Nonempty (Certificate G c (nonneighbors G D c x) x) :=
  exists_certificate G c (nonneighbors G D c x) x hx hc
    (active_not_mem_nonneighbors G D c x) (nonneighbors_positive G D c x)
    (nonneighbors_uncovered G D c x)

namespace Certificate

variable {G : RGraph V r} {c : V} {N : Finset V} {x : V → ℝ}

theorem mean_active (C : Certificate G c N x) : C.law.expect (fun y => y c) = x c :=
  C.mean_coordinate c

/-- The all-or-nothing active mass and its conserved mean determine the exact
third moment, independently of the order of the active-first merges. -/
theorem mean_active_cube (C : Certificate G c N x) :
    C.law.expect (fun y => (y c) ^ 3) = x c * (x c + ∑ v ∈ N, x v) ^ 2 := by
  have hid : C.law.All (fun y => (y c) ^ 3 = (x c + ∑ v ∈ N, x v) ^ 2 * y c) := by
    apply C.active.imp
    intro y hy
    rcases hy with hzero | hfull
    · rw [hzero]
      ring
    · rw [hfull]
      ring
  rw [FiniteLaw.expect_congr hid, FiniteLaw.expect_smul, C.mean_active]
  ring

theorem mean_score (C : Certificate G c N x) (κ : ℝ) :
    C.law.expect (fun y => G.edgePolynomial y + κ * (y c) ^ 3) =
      G.edgePolynomial x + κ * x c * (x c + ∑ v ∈ N, x v) ^ 2 := by
  rw [FiniteLaw.expect_add, C.mean_outer, FiniteLaw.expect_smul, C.mean_active_cube]
  ring

/-- The exact gain after upgrading the retained actual inner coefficient. -/
theorem mean_upgraded_score (C : Certificate G c N x) (κ ℓ : ℝ) :
    C.law.expect (fun y => G.edgePolynomial y + ℓ * (y c) ^ 3) =
      (G.edgePolynomial x + κ * (x c) ^ 3) + (ℓ - κ) * (x c) ^ 3 +
        ℓ * x c * (∑ v ∈ N, x v) * (2 * x c + ∑ v ∈ N, x v) := by
  rw [C.mean_score]
  ring

theorem mean_category (C : Certificate G c N x) (A : Finset V) :
    C.law.expect (fun y => ∑ v ∈ A, y v) = ∑ v ∈ A, x v := by
  rw [FiniteLaw.expect_sum]
  exact Finset.sum_congr rfl (fun v _ => C.mean_coordinate v)

end Certificate
end TuranUniversality.StructuralThree.ActiveFirstReduction
