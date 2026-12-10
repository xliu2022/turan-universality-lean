module

public import TuranUniversality.StructuralThree.FiniteDecoratedEdgeLaw
public import TuranUniversality.StructuralThree.ProtectedRandomReduction

@[expose] public section

/-! # Protected endpoint reduction preserves every actual outer subgraph

The strong law keeps the same original inner decoration and every guarantee
of the earlier certificate. Its additional exact identity is proved at both
stages of the actual finite random procedure.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ProtectedRandomReduction

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

structure StrongCertificate (G : RGraph V r) (D U : Finset V) (κ : ℝ) (x : V → ℝ)
    extends Certificate G D U κ x where
  mean_subgraph : ∀ J : RGraph V r, J.edges ⊆ G.edges →
    law.expect (fun s => J.edgePolynomial s.2) = J.edgePolynomial x

theorem exists_strong_certificate (G : RGraph V r) (D U : Finset V) (hUD : U ⊆ D)
    (hG : RandomClone.AtMostOne G U) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U) :
    Nonempty (StrongCertificate G D U κ x) := by
  classical
  let hxU := fun v (_ : v ∈ U) => hx.1 v
  let μ₀ := RandomClone.endpointLaw x U hxU ha
  have hμ₀ : μ₀.All (fun u => u ∈ U ∧ 0 < x u) :=
    RandomClone.endpointLaw_all x U hxU ha
  let ν := μ₀.attach hμ₀
  let C : (u : {u : V // u ∈ U ∧ 0 < x u}) →
      FiniteDecoratedReduction.StrongCertificate G D u.val κ (RandomClone.weights x U u.val) :=
    fun u => Classical.choice (FiniteDecoratedReduction.exists_strong_certificate G D u.val hκ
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
    mean_score := ?_
    mean_subgraph := ?_ }⟩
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
    exact ((C u).toCertificate.zero_stays_zero (RandomClone.weights_other x U u.val v hv hvu)).of_leaf hy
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
  · intro J hJ
    rw [FiniteLaw.expect_bind]
    calc
      ν.expect (fun u => (branch u).expect (fun s => J.edgePolynomial s.2)) =
          ν.expect (fun u => J.edgePolynomial (RandomClone.weights x U u.val)) := by
        apply FiniteLaw.expect_congr (ν.all_of_forall _)
        intro u
        rw [FiniteLaw.expect_map]
        exact (C u).mean_subgraph J hJ
      _ = _ := by
        rw [FiniteLaw.expect_attach μ₀ hμ₀ (fun u => J.edgePolynomial (RandomClone.weights x U u))]
        exact RandomClone.endpointLaw_expected_outer J x U hxU ha
          (fun e he => hG e (hJ he))

/-- The protected strong law starts from the actual full graph score. -/
theorem exists_strong_certificate_with_inner (G J : RGraph V 3) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U) :
    ∃ C : StrongCertificate G D U (innerCoefficient J U x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (terminalScore G (innerCoefficient J U x)) := by
  have hκ : 0 ≤ innerCoefficient J U x :=
    J.edgePolynomial_nonneg (innerWeights_nonneg U x (fun v _ => hx.1 v))
  obtain ⟨C⟩ := exists_strong_certificate G D U hUD hG hκ x hx ha
  refine ⟨C, ?_⟩
  rw [ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x
    (fun v _ => hx.1 v)]
  exact C.mean_score

end TuranUniversality.StructuralThree.ProtectedRandomReduction
