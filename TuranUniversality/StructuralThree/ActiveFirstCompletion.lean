module

public import TuranUniversality.StructuralThree.FiniteDecoratedReduction
public import TuranUniversality.StructuralThree.FiniteLawAttach
public import TuranUniversality.StructuralThree.ActiveFirstReduction

@[expose] public section

/-! # Completing an active-first reduction using only exterior merges

Once the surviving active point is adjacent to every positive exterior point,
all remaining uncovered-pair merges can be restricted to the exterior. Such
merges retain the active mass in every outcome, not merely in expectation.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ActiveFirstCompletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

/-- Every positive exterior point is covered with the positive active point. -/
def ActiveCovered (G : RGraph V r) (D : Finset V) (c : V) (y : V → ℝ) : Prop :=
  ∀ b ∈ D, b ≠ c → 0 < y c → 0 < y b → ∃ e ∈ G.edges, c ∈ e ∧ b ∈ e

/-- Shrinking the support and covering every exterior pair gives full reduction. -/
theorem reduced_of_exterior (G : RGraph V r) (D : Finset V) (c : V)
    (y z : V → ℝ) (hcover : ActiveCovered G D c y)
    (hsub : RandomMerge.positiveSupport z ⊆ RandomMerge.positiveSupport y)
    (hred : FiniteDecoratedReduction.Reduced G (D.erase c) z) :
    FiniteDecoratedReduction.Reduced G D z := by
  intro a ha b hb hza hzb hab
  have hya : 0 < y a := (RandomMerge.mem_positiveSupport y a).mp
    (hsub ((RandomMerge.mem_positiveSupport z a).mpr hza))
  have hyb : 0 < y b := (RandomMerge.mem_positiveSupport y b).mp
    (hsub ((RandomMerge.mem_positiveSupport z b).mpr hzb))
  by_cases hac : a = c
  · subst a
    exact hcover b hb (Ne.symm hab) hya hyb
  · by_cases hbc : b = c
    · subst b
      obtain ⟨e, he, hc, hea⟩ := hcover a ha hab hyb hya
      exact ⟨e, he, hea, hc⟩
    · exact hred a (Finset.mem_erase.mpr ⟨hac, ha⟩)
        b (Finset.mem_erase.mpr ⟨hbc, hb⟩) hza hzb hab

namespace ExteriorCertificate

variable {G : RGraph V r} {D : Finset V} {c : V} {κ : ℝ} {y : V → ℝ}

theorem all_active_fixed (C : FiniteDecoratedReduction.Certificate G (D.erase c) c κ y) :
    C.law.All (fun z => z c = y c) :=
  C.outside.imp fun z hz => hz c (by simp)

theorem all_reduced (C : FiniteDecoratedReduction.Certificate G (D.erase c) c κ y)
    (hcover : ActiveCovered G D c y) :
    C.law.All (FiniteDecoratedReduction.Reduced G D) :=
  (C.support_subset.and C.reduced).imp fun z hz =>
    reduced_of_exterior G D c y z hcover hz.1 hz.2

theorem mean_active_cube (C : FiniteDecoratedReduction.Certificate G (D.erase c) c κ y) :
    C.law.expect (fun z => (z c) ^ 3) = (y c) ^ 3 := by
  calc
    _ = C.law.expect (fun _ => (y c) ^ 3) :=
      FiniteLaw.expect_congr ((all_active_fixed C).imp fun _ hz => by rw [hz])
    _ = _ := FiniteLaw.expect_const _ _

/-- Exterior completion preserves the score exactly at every fixed coefficient. -/
theorem mean_score (C : FiniteDecoratedReduction.Certificate G (D.erase c) c κ y) (ℓ : ℝ) :
    C.law.expect (DecoratedMerge.score G c ℓ) = DecoratedMerge.score G c ℓ y := by
  change C.law.expect (fun z => G.edgePolynomial z + ℓ * (z c) ^ 3) =
    G.edgePolynomial y + ℓ * (y c) ^ 3
  rw [FiniteLaw.expect_add, FiniteLaw.expect_smul, C.mean_outer, mean_active_cube C]

end ExteriorCertificate

/-- The complete terminal law after the active-first and exterior phases.
The coefficient is absent from the structure: the same law works at every
coefficient of the retained fixed decoration. -/
structure Certificate (G : RGraph V r) (D : Finset V) (c : V)
    (N : Finset V) (x : V → ℝ) where
  law : FiniteLaw (V → ℝ)
  probability : law.All ProbabilityWeights
  reduced : law.All (FiniteDecoratedReduction.Reduced G D)
  support_subset : law.All (fun y => RandomMerge.positiveSupport y ⊆ RandomMerge.positiveSupport x)
  outside : law.All (fun y => ∀ v ∉ D, y v = x v)
  active : law.All (fun y => y c = 0 ∨ y c = x c + ∑ v ∈ N, x v)
  cleared : law.All (fun y => 0 < y c → ∀ v ∈ N, y v = 0)
  mean_coordinate : ∀ v, law.expect (fun y => y v) = x v
  mean_outer : law.expect G.edgePolynomial = G.edgePolynomial x
  mean_active_cube : law.expect (fun y => (y c) ^ 3) =
    x c * (x c + ∑ v ∈ N, x v) ^ 2

/-- Clearing every initially positive uncovered neighbor makes the surviving
active point covered with every remaining positive exterior point. -/
theorem active_covered (G : RGraph V r) (D : Finset V) (c : V) (N : Finset V)
    (x : V → ℝ) (A : ActiveFirstReduction.Certificate G c N x)
    (hcomplete : ∀ b ∈ D, b ≠ c → 0 < x b → RandomMerge.PairUncovered G c b → b ∈ N) :
    A.law.All (ActiveCovered G D c) := by
  classical
  apply (A.support_subset.and A.cleared).imp
  intro y hy b hb hbc hyc hyb
  have hxb : 0 < x b := (RandomMerge.mem_positiveSupport x b).mp
    (hy.1 ((RandomMerge.mem_positiveSupport y b).mpr hyb))
  by_contra hnone
  have hun : RandomMerge.PairUncovered G c b := by
    intro e he hcb
    exact hnone ⟨e, he, hcb⟩
  have hzero := hy.2 hyc b (hcomplete b hb hbc hxb hun)
  linarith

/-- Finish an existing active-first law using only exterior merges.
Every terminal state is fully pair-covered, and the active cubic moment is
exactly the one obtained in the first phase. -/
theorem exists_certificate_of_active_first (G : RGraph V r) (D : Finset V) (c : V)
    (N : Finset V) (x : V → ℝ) (A : ActiveFirstReduction.Certificate G c N x)
    (hcD : c ∈ D) (hND : N ⊆ D)
    (hcomplete : ∀ b ∈ D, b ≠ c → 0 < x b → RandomMerge.PairUncovered G c b → b ∈ N) :
    Nonempty (Certificate G D c N x) := by
  classical
  have hcovered := active_covered G D c N x A hcomplete
  have hgood : A.law.All (fun y => ProbabilityWeights y ∧ ActiveCovered G D c y) :=
    A.probability.and hcovered
  let ν := A.law.attach hgood
  let C : (y : {y : V → ℝ // ProbabilityWeights y ∧ ActiveCovered G D c y}) →
      FiniteDecoratedReduction.Certificate G (D.erase c) c 0 y.val :=
    fun y => Classical.choice (FiniteDecoratedReduction.exists_certificate G (D.erase c) c
      (le_refl 0) y.val y.property.1)
  have hνsupport : ν.All (fun y =>
      RandomMerge.positiveSupport y.val ⊆ RandomMerge.positiveSupport x) :=
    (FiniteLaw.all_attach_val A.law hgood _).mpr A.support_subset
  have hνoutside : ν.All (fun y => ∀ v ∉ D, y.val v = x v) := by
    apply (FiniteLaw.all_attach_val A.law hgood (fun y : V → ℝ => ∀ v ∉ D, y v = x v)).mpr
    apply A.outside.imp
    intro y hy v hv
    exact hy v (fun hvc => hv (hvc ▸ hcD)) (fun hvN => hv (hND hvN))
  have hνactive : ν.All (fun y => y.val c = 0 ∨ y.val c = x c + ∑ v ∈ N, x v) :=
    (FiniteLaw.all_attach_val A.law hgood _).mpr A.active
  have hνcleared : ν.All (fun y => 0 < y.val c → ∀ v ∈ N, y.val v = 0) :=
    (FiniteLaw.all_attach_val A.law hgood _).mpr A.cleared
  refine ⟨{
    law := ν.bind (fun y => (C y).law)
    probability := ?_
    reduced := ?_
    support_subset := ?_
    outside := ?_
    active := ?_
    cleared := ?_
    mean_coordinate := ?_
    mean_outer := ?_
    mean_active_cube := ?_ }⟩
  · apply (FiniteLaw.all_bind _ _ _).mpr
    exact ν.all_of_forall (fun y => (C y).probability)
  · apply (FiniteLaw.all_bind _ _ _).mpr
    exact ν.all_of_forall (fun y => ExteriorCertificate.all_reduced (C y) y.property.2)
  · apply (FiniteLaw.all_bind _ _ _).mpr
    exact hνsupport.imp (fun y hy => (C y).support_subset.imp (fun z hz => hz.trans hy))
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply hνoutside.imp
    intro y hy
    apply (C y).outside.imp
    intro z hz v hv
    rw [hz v (fun hv' => hv (Finset.mem_erase.mp hv').2), hy v hv]
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply hνactive.imp
    intro y hy
    exact (ExteriorCertificate.all_active_fixed (C y)).imp (fun z hz => by rw [hz]; exact hy)
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply hνcleared.imp
    intro y hy
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro z hz hzc v hv
    have hzc' : z c = y.val c := (ExteriorCertificate.all_active_fixed (C y)).of_leaf hz
    exact ((C y).zero_stays_zero (hy (hzc' ▸ hzc) v hv)).of_leaf hz
  · intro v
    rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun y => (C y).law.expect (fun z => z v)) =
          ν.expect (fun y => y.val v) :=
        FiniteLaw.expect_congr (ν.all_of_forall (fun y => (C y).mean_coordinate v))
      _ = A.law.expect (fun y => y v) := FiniteLaw.expect_attach A.law hgood (fun y => y v)
      _ = x v := A.mean_coordinate v
  · rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun y => (C y).law.expect G.edgePolynomial) =
          ν.expect (fun y => G.edgePolynomial y.val) :=
        FiniteLaw.expect_congr (ν.all_of_forall (fun y => (C y).mean_outer))
      _ = A.law.expect G.edgePolynomial := FiniteLaw.expect_attach A.law hgood _
      _ = G.edgePolynomial x := A.mean_outer
  · rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun y => (C y).law.expect (fun z => (z c) ^ 3)) =
          ν.expect (fun y => (y.val c) ^ 3) :=
        FiniteLaw.expect_congr (ν.all_of_forall
          (fun y => ExteriorCertificate.mean_active_cube (C y)))
      _ = A.law.expect (fun y => (y c) ^ 3) :=
        FiniteLaw.expect_attach A.law hgood (fun y => (y c) ^ 3)
      _ = _ := A.mean_active_cube

/-- The concrete active-first schedule followed by an exterior-only completion. -/
theorem exists_certificate (G : RGraph V r) (D : Finset V) (c : V) (N : Finset V)
    (x : V → ℝ) (hx : ProbabilityWeights x) (hc : 0 < x c) (hcD : c ∈ D)
    (hcn : c ∉ N) (hND : N ⊆ D) (hN : ∀ v ∈ N, 0 < x v)
    (hun : ∀ v ∈ N, RandomMerge.PairUncovered G c v)
    (hcomplete : ∀ b ∈ D, b ≠ c → 0 < x b → RandomMerge.PairUncovered G c b → b ∈ N) :
    Nonempty (Certificate G D c N x) := by
  obtain ⟨A⟩ := ActiveFirstReduction.exists_certificate G c N x hx hc hcn hN hun
  exact exists_certificate_of_active_first G D c N x A hcD hND hcomplete

namespace Certificate

variable {G : RGraph V r} {D : Finset V} {c : V} {N : Finset V} {x : V → ℝ}

theorem mean_score (C : Certificate G D c N x) (κ : ℝ) :
    C.law.expect (fun y => G.edgePolynomial y + κ * (y c) ^ 3) =
      G.edgePolynomial x + κ * x c * (x c + ∑ v ∈ N, x v) ^ 2 := by
  rw [FiniteLaw.expect_add, C.mean_outer, FiniteLaw.expect_smul, C.mean_active_cube]
  ring

/-- The full reduced terminal law realizes the exact upgraded-coefficient gain. -/
theorem mean_upgraded_score (C : Certificate G D c N x) (κ ℓ : ℝ) :
    C.law.expect (fun y => G.edgePolynomial y + ℓ * (y c) ^ 3) =
      (G.edgePolynomial x + κ * (x c) ^ 3) + (ℓ - κ) * (x c) ^ 3 +
        ℓ * x c * (∑ v ∈ N, x v) * (2 * x c + ∑ v ∈ N, x v) := by
  rw [C.mean_score]
  ring

theorem mean_category (C : Certificate G D c N x) (A : Finset V) :
    C.law.expect (fun y => ∑ v ∈ A, y v) = ∑ v ∈ A, x v := by
  rw [FiniteLaw.expect_sum]
  exact Finset.sum_congr rfl (fun v _ => C.mean_coordinate v)

theorem original_nonneg (C : Certificate G D c N x) (v : V) : 0 ≤ x v := by
  rw [← C.mean_coordinate v]
  exact FiniteLaw.expect_nonneg (C.probability.imp fun y hy => hy.1 v)

/-- The full terminal upper bound controls the two explicit active-first gains. -/
theorem upgraded_gain_le_deficit (C : Certificate G D c N x) (κ ℓ F : ℝ)
    (hterminal : C.law.All (fun y => G.edgePolynomial y + ℓ * (y c) ^ 3 ≤ F)) :
    (ℓ - κ) * (x c) ^ 3 +
        ℓ * x c * (∑ v ∈ N, x v) * (2 * x c + ∑ v ∈ N, x v) ≤
      F - (G.edgePolynomial x + κ * (x c) ^ 3) := by
  have h := FiniteLaw.expect_le hterminal
  rw [C.mean_upgraded_score κ ℓ] at h
  linarith

/-- A finite near-extremal version, with explicit coefficients in both bounds. -/
theorem coefficient_and_nonneighbor_deficit (C : Certificate G D c N x) (κ ℓ F : ℝ)
    (hc : 0 < x c) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hterminal : C.law.All (fun y => G.edgePolynomial y + ℓ * (y c) ^ 3 ≤ F)) :
    ℓ - κ ≤ (F - (G.edgePolynomial x + κ * (x c) ^ 3)) / (x c) ^ 3 ∧
      (∑ v ∈ N, x v) ≤
        (F - (G.edgePolynomial x + κ * (x c) ^ 3)) / (2 * ℓ * (x c) ^ 2) :=
  RandomMergeArithmetic.upgraded_gain_quantitative hc
    (Finset.sum_nonneg (fun v _ => C.original_nonneg v)) hℓ hκ
    (C.upgraded_gain_le_deficit κ ℓ F hterminal)

/-- At the upper bound, the actual finite reduction forces coefficient
saturation and zero total mass of the uncovered exterior neighbors. -/
theorem coefficient_and_nonneighbor_rigidity (C : Certificate G D c N x) (κ ℓ F : ℝ)
    (hc : 0 < x c) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (heq : G.edgePolynomial x + κ * (x c) ^ 3 = F)
    (hterminal : C.law.All (fun y => G.edgePolynomial y + ℓ * (y c) ^ 3 ≤ F)) :
    κ = ℓ ∧ (∑ v ∈ N, x v) = 0 := by
  have hb : 0 ≤ ∑ v ∈ N, x v := Finset.sum_nonneg (fun v _ => C.original_nonneg v)
  have hgain := C.upgraded_gain_le_deficit κ ℓ F hterminal
  rw [heq, sub_self] at hgain
  have hnonneg := RandomMergeArithmetic.upgraded_gain_nonneg hc.le hb hℓ.le hκ
  exact (RandomMergeArithmetic.upgraded_gain_eq_zero_iff hc hb hℓ hκ).mp
    (le_antisymm hgain hnonneg)

end Certificate

/-- There is no guessed nonneighbor set: the finite graph determines it. -/
theorem exists_canonical_certificate (G : RGraph V r) (D : Finset V) (c : V)
    (x : V → ℝ) (hx : ProbabilityWeights x) (hc : 0 < x c) (hcD : c ∈ D) :
    Nonempty (Certificate G D c (ActiveFirstReduction.nonneighbors G D c x) x) := by
  apply exists_certificate G D c (ActiveFirstReduction.nonneighbors G D c x) x hx hc hcD
    (ActiveFirstReduction.active_not_mem_nonneighbors G D c x)
    (ActiveFirstReduction.nonneighbors_subset G D c x)
    (ActiveFirstReduction.nonneighbors_positive G D c x)
    (ActiveFirstReduction.nonneighbors_uncovered G D c x)
  intro b hb hbc hxb hun
  exact (ActiveFirstReduction.mem_nonneighbors G D c x b).mpr ⟨hb, hbc, hxb, hun⟩

end TuranUniversality.StructuralThree.ActiveFirstCompletion
