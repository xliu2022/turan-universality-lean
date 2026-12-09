module

public import TuranUniversality.StructuralThree.FiniteDecoratedReduction
public import TuranUniversality.StructuralThree.FiniteCloneLaw
public import TuranUniversality.StructuralThree.FiniteLawAttach
public import TuranUniversality.StructuralThree.FiniteLawTransfer
public import TuranUniversality.StructuralThree.ProtectedPayloadGraph
public import TuranUniversality.StructuralThree.PositivePatternLegality

@[expose] public section

/-! # Combining endpoint sampling and finite decorated reduction

This is the complete finite probabilistic construction on actual outer and
inner edge sets. First choose a positive original endpoint and retain its
outer row. Then perform the terminating uncovered-pair merges. Every terminal
state remembers the selected endpoint and retains the same normalized inner
graph as its possible decoration. No inner vertex is identified with another.

The construction proves polynomial, mass, support, and termination statements.
The separate assertion that the manuscript's concrete guarded forbidden
grammar admits every such coarse state is not part of this theorem.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ProtectedRandomReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

def terminalScore (G : RGraph V r) (κ : ℝ) (s : V × (V → ℝ)) : ℝ :=
  DecoratedMerge.score G s.1 κ s.2

/-- The law remembers the original endpoint chosen to carry the fixed decoration. -/
structure Certificate (G : RGraph V r) (D U : Finset V) (κ : ℝ) (x : V → ℝ) where
  law : FiniteLaw (V × (V → ℝ))
  origin : law.All (fun s => s.1 ∈ U ∧ 0 < x s.1)
  probability : law.All (fun s => ProbabilityWeights s.2)
  reduced : law.All (fun s => FiniteDecoratedReduction.Reduced G D s.2)
  outside : law.All (fun s => ∀ v ∉ D, s.2 v = x v)
  single_endpoint : law.All (fun s => ∀ v ∈ U, v ≠ s.1 → s.2 v = 0)
  support_subset : law.All (fun s =>
    RandomMerge.positiveSupport s.2 ⊆ RandomMerge.positiveSupport x)
  mean_coordinate : ∀ v, law.expect (fun s => s.2 v) = x v
  mean_active : law.expect (fun s => s.2 s.1) = RandomClone.mass x U
  mean_outer : law.expect (fun s => G.edgePolynomial s.2) = G.edgePolynomial x
  mean_score : G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 ≤
    law.expect (terminalScore G κ)

/-- An actual finite law, constructed from the two previously checked operations. -/
theorem exists_certificate (G : RGraph V r) (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U) :
    Nonempty (Certificate G D U κ x) := by
  classical
  let hxU := fun v (_ : v ∈ U) => hx.1 v
  let μ₀ := RandomClone.endpointLaw x U hxU ha
  have hμ₀ : μ₀.All (fun u => u ∈ U ∧ 0 < x u) :=
    RandomClone.endpointLaw_all x U hxU ha
  let ν := μ₀.attach hμ₀
  let C : (u : {u : V // u ∈ U ∧ 0 < x u}) →
      FiniteDecoratedReduction.Certificate G D u.val κ (RandomClone.weights x U u.val) :=
    fun u => Classical.choice (FiniteDecoratedReduction.exists_certificate G D u.val hκ
      (RandomClone.weights x U u.val) (RandomClone.probabilityWeights x U u.val u.property.1 hx))
  let branch := fun u : {u : V // u ∈ U ∧ 0 < x u} =>
    (C u).law.map (fun y => (u.val, y))
  refine ⟨{
    law := ν.bind branch
    origin := ?_
    probability := ?_
    reduced := ?_
    outside := ?_
    single_endpoint := ?_
    support_subset := ?_
    mean_coordinate := ?_
    mean_active := ?_
    mean_outer := ?_
    mean_score := ?_ }⟩
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    exact (C u).law.all_of_forall (fun _ => u.property)
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    exact (C u).probability
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    exact (C u).reduced
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    apply (C u).outside.imp
    intro y hy v hv
    change y v = x v
    rw [hy v hv, RandomClone.weights_outside x U u.val v (fun hvU => hv (hUD hvU))]
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    apply (FiniteLaw.all_iff_forall_leaf _ _).mpr
    intro y hy v hv hvu
    exact ((C u).zero_stays_zero (RandomClone.weights_other x U u.val v hv hvu)).of_leaf hy
  · apply (FiniteLaw.all_bind _ _ _).mpr
    apply ν.all_of_forall
    intro u
    apply (FiniteLaw.all_map _ _ _).mpr
    apply (C u).support_subset.imp
    intro y hy
    apply hy.trans
    intro v hv
    apply (RandomMerge.mem_positiveSupport x v).mpr
    exact PositiveSupport.clone_positive_subset x U u.val u.property.2 v
      ((RandomMerge.mem_positiveSupport _ v).mp hv)
  · intro v
    rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun u => (branch u).expect (fun s => s.2 v)) =
          ν.expect (fun u => RandomClone.weights x U u.val v) := by
        apply FiniteLaw.expect_congr (ν.all_of_forall _)
        intro u
        rw [FiniteLaw.expect_map]
        exact (C u).mean_coordinate v
      _ = x v := by
        rw [FiniteLaw.expect_attach μ₀ hμ₀ (fun u => RandomClone.weights x U u v)]
        exact RandomClone.endpointLaw_expected_coordinate x U hxU ha v
  · rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun u => (branch u).expect (fun s => s.2 s.1)) =
          ν.expect (fun _ => RandomClone.mass x U) := by
        apply FiniteLaw.expect_congr (ν.all_of_forall _)
        intro u
        rw [FiniteLaw.expect_map, (C u).mean_coordinate,
          RandomClone.weights_self x U u.val u.property.1]
      _ = _ := FiniteLaw.expect_const _ _
  · rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun u => (branch u).expect (fun s => G.edgePolynomial s.2)) =
          ν.expect (fun u => G.edgePolynomial (RandomClone.weights x U u.val)) := by
        apply FiniteLaw.expect_congr (ν.all_of_forall _)
        intro u
        rw [FiniteLaw.expect_map]
        exact (C u).mean_outer
      _ = _ := by
        rw [FiniteLaw.expect_attach μ₀ hμ₀ (fun u => G.edgePolynomial (RandomClone.weights x U u))]
        exact RandomClone.endpointLaw_expected_outer G x U hxU ha hG
  · rw [FiniteLaw.expect_bind]
    calc
      G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 =
          ν.expect (fun u => DecoratedMerge.score G u.val κ (RandomClone.weights x U u.val)) := by
        rw [FiniteLaw.expect_attach μ₀ hμ₀
          (fun u => DecoratedMerge.score G u κ (RandomClone.weights x U u))]
        exact (RandomClone.endpointLaw_expected_decorated_score G x U hxU ha hG κ).symm
      _ ≤ ν.expect (fun u => (branch u).expect (terminalScore G κ)) := by
        apply FiniteLaw.expect_mono (ν.all_of_forall _)
        intro u
        rw [FiniteLaw.expect_map]
        exact (C u).mean_score

namespace Certificate

variable {G : RGraph V r} {D U : Finset V} {κ : ℝ} {x : V → ℝ}

theorem mean_category (C : Certificate G D U κ x) (A : Finset V) :
    C.law.expect (fun s => ∑ v ∈ A, s.2 v) = ∑ v ∈ A, x v := by
  rw [FiniteLaw.expect_sum]
  exact Finset.sum_congr rfl (fun v _ => C.mean_coordinate v)

/-- A terminal linear ambiguity penalty transfers to the original presentation. -/
theorem category_deficit (C : Certificate G D U κ x) (A : Finset V) (F d : ℝ)
    (hterminal : C.law.All (fun s => d * (∑ v ∈ A, s.2 v) ≤ F - terminalScore G κ s)) :
    d * (∑ v ∈ A, x v) ≤ F - (G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3) :=
  C.law.linear_deficit (terminalScore G κ) (fun s => ∑ v ∈ A, s.2 v)
    _ F d _ C.mean_score (C.mean_category A) hterminal

/-- Jensen transfers a cubic active-mass deficit through both random stages. -/
theorem active_cubic_deficit (C : Certificate G D U κ x) (F d : ℝ) (hd : 0 ≤ d)
    (hterminal : C.law.All (fun s => d * (s.2 s.1) ^ 3 ≤ F - terminalScore G κ s)) :
    d * (RandomClone.mass x U) ^ 3 ≤
      F - (G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3) :=
  C.law.cubic_deficit (terminalScore G κ) (fun s => s.2 s.1)
    _ F d _ hd (C.probability.imp fun s hs => hs.1 s.1) C.mean_score C.mean_active hterminal

/-- The initial score is bounded by any common upper bound on actual terminal outcomes. -/
theorem score_le (C : Certificate G D U κ x) (F : ℝ)
    (hterminal : C.law.All (fun s => terminalScore G κ s ≤ F)) :
    G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 ≤ F :=
  C.mean_score.trans (FiniteLaw.expect_le hterminal)

end Certificate

/-- Start with the actual union of the outer and inner edge sets. The normalized
inner coefficient is derived from that inner graph at its original weights. -/
theorem exists_certificate_with_inner (G J : RGraph V 3) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U) :
    ∃ C : Certificate G D U (innerCoefficient J U x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (terminalScore G (innerCoefficient J U x)) := by
  have hκ : 0 ≤ innerCoefficient J U x :=
    J.edgePolynomial_nonneg (innerWeights_nonneg U x (fun v _ => hx.1 v))
  obtain ⟨C⟩ := exists_certificate G D U hUD hG hκ x hx ha
  refine ⟨C, ?_⟩
  rw [ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x
    (fun v _ => hx.1 v)]
  exact C.mean_score

end TuranUniversality.StructuralThree.ProtectedRandomReduction
