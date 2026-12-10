module

public import TuranUniversality.StructuralThree.OrdinaryFrameDensity
public import TuranUniversality.StructuralThree.InnerGapEnvelope

@[expose] public section

/-! # The actual score forces a uniform positive frame density

The fixed scalar localization bounds imply positive mass in every root
and physical type.  Substitution into the literal frame count removes any
separate density premise, even before exact optimization or convergence.
-/

noncomputable section

open scoped BigOperators

namespace TuranUniversality.StructuralThree.OrdinaryCodeFrame

open Weighted StructuralPhysicalTypes

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

def densityFloor (q : ℕ) : ℝ := (15/(16*(q:ℝ)))^q * (7/(16*(q:ℝ)))^3

theorem densityFloor_pos {q : ℕ} (hq : 0 < q) : 0 < densityFloor q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  unfold densityFloor
  positivity

universe u v w c
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal : State → Bool}
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {S : ScalarData Roots (Kind State terminal) Module}
  {Data : Type w} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Nonempty (Roots ⊕ Kind State terminal)]

theorem density_lower_of_near_score (P : SaturatedPresentation S Data Components)
    (A : Fin 3 → Kind State terminal) (z : Roots → ℝ) (x : Data → ℝ)
    (hprob : ProbabilityWeights (Sum.elim z x))
    (ε u : ℝ) (L ℓ : ℕ) (h : StructuralScoreLocalization.Thresholds terminal S ε u L ℓ)
    (hinner : P.inner.edgePolynomial x ≤ (1/6-ε)*(∑ d, x d)^3)
    (hnear : S.macroMaximum - 1/(Fintype.card Roots:ℝ)^3 ≤
      P.graph.edgePolynomial (Sum.elim z x)) :
    densityFloor (Fintype.card Roots) ≤ (graph S.codes A).weightedHomDensity P.graph (Sum.elim z x) := by
  have hz : ∀ r, 0 ≤ z r := fun r => hprob.1 (.inl r)
  have hx : ∀ d, 0 ≤ x d := fun d => hprob.1 (.inr d)
  have hm : rootMass z + (typeMass ((typePartition P.kind).mass x) + 0) = 1 := by
    rw [typeMass_mass, add_zero]
    simpa only [rootMass, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hprob.2
  have hcap : P.graph.edgePolynomial (Sum.elim z x) ≤
      S.cappedScore z ((typePartition P.kind).mass x) 0 0 ε := by
    have hp := P.edgePolynomial_le_phi_add_inner z x hz
    unfold ScalarData.cappedScore ScalarData.cappedPhi
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, sub_zero, typeMass_mass]
    exact hp.trans (add_le_add le_rfl hinner)
  have hmargin := S.pointwise_strict_margins_near_maximum z ((typePartition P.kind).mass x)
    0 0 ε (P.graph.edgePolynomial (Sum.elim z x)) L h.ambiguity.kinds_pos
    hz (mass_nonneg P.kind x hx) (by norm_num) (by norm_num) hm h.ambiguity.epsilon_pos
    h.ambiguity.epsilon_mass h.ambiguity.module_bound h.ambiguity.reference_size
    h.ambiguity.localization_size h.ambiguity.quartic_size hcap hnear h.root_size h.type_size
  have hq : (0:ℝ) < Fintype.card Roots := by exact_mod_cast h.ambiguity.roots_pos
  have hr : (15/(16*(Fintype.card Roots:ℝ)))^(Fintype.card Roots) ≤ ∏ r, z r := by
    calc
      _ = ∏ _ : Roots, (15/(16*(Fintype.card Roots:ℝ))) := by
        simp only [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ r, z r := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun r _ => (hmargin.1 r).1.le)
  have ht : (7/(16*(Fintype.card Roots:ℝ)))^3 ≤
      ∏ i : Fin 3, (typePartition P.kind).mass x (A i) := by
    calc
      _ = ∏ _ : Fin 3, (7/(16*(Fintype.card Roots:ℝ))) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin 3, (typePartition P.kind).mass x (A i) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hmargin.2 (A i)).1.le)
  exact (mul_le_mul hr ht (by positivity) (Finset.prod_nonneg (fun r _ => hz r))).trans
    (density_lower P A z x hz hx)

end TuranUniversality.StructuralThree.OrdinaryCodeFrame

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted OrdinaryCodeFrame TuranUniversality.Computation Effective

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

universe u v
variable {Data : Type u} {Components : Type v}
  [Fintype Data] [DecidableEq Data] [Fintype Components]

theorem Parameters.presentation_inner_gap (p : Parameters) (β : BinaryWord)
    (P : SaturatedPresentation p.scalar Data Components)
    (hP : RootedGraphPatterns.Free (p.rootedFamily β) P.graph) :
    P.inner.lagrangian ≤ 1 - 6 * OrdinaryConcreteDeclaredReduction.epsilon := by
  have hm := (StructuralWindowCompiler.model_iff
    (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
    (StructuralClockedMachine.seed p.padding) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock (StructuralClockedMachine.rules p.padding β) P.graph).mp hP
  have hin : P.inner.IsHom (RootedGraphSplit.inner P.graph) Sum.inr := by
    intro e he
    apply (GuardedEndpointModel.mem_innerPart P.graph _).mpr
    refine ⟨?_, ?_⟩
    swap
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp (Finset.mem_toLeft.mp hr)
      cases hd
    apply Finset.mem_image.mpr
    refine ⟨(∅,e), ?_, ?_⟩
    · apply (P.model.mem_dataTriples e).mp
      simpa [SaturatedPresentation.model, TypedModel.model, LinkData.model_dataTriples, TypedModel.links] using he
    · simp [Finset.map_eq_image, Function.Embedding.inr]
  have hfree : (decodeGraph (forbiddenCompiler β)).HomFree P.inner := by
    rintro ⟨f,hf⟩
    exact hm.endpoint.inner_free ⟨Sum.inr ∘ f, hin.comp hf⟩
  have hu := ConcreteInnerGap.uniformUpper_bounds.1
  apply (P.inner.lagrangian_le_iff (by unfold OrdinaryConcreteDeclaredReduction.epsilon; linarith)).mpr
  intro x hx
  have hb := ConcreteInnerGap.forbiddenCompiler_weighted_bound β P.inner hfree x hx
  norm_num [Nat.factorial]
  unfold OrdinaryConcreteDeclaredReduction.epsilon
  linarith

/-- For the actual fixed family, even the inner cubic bound is derived
from avoidance. The only varying premise is the host's own near-maximal score. -/
theorem Parameters.frame_density_lower_of_near_score (p : Parameters) (β : BinaryWord)
    (P : SaturatedPresentation p.scalar Data Components)
    (hP : RootedGraphPatterns.Free (p.rootedFamily β) P.graph)
    (z : p.Roots → ℝ) (x : Data → ℝ) (hprob : ProbabilityWeights (Sum.elim z x))
    (hnear : p.scalar.macroMaximum - 1/(Fintype.card p.Roots:ℝ)^3 ≤
      P.graph.edgePolynomial (Sum.elim z x)) :
    densityFloor (Fintype.card p.Roots) ≤ p.frame.weightedHomDensity P.graph (Sum.elim z x) := by
  exact density_lower_of_near_score P
    (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding))
    z x hprob OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
    (2*p.moduleHalf) (2*p.moduleHalf) p.thresholds
    (inner_reward_bound_of_lagrangian_gap P.inner x OrdinaryConcreteDeclaredReduction.epsilon
      (fun d => hprob.1 (.inr d)) (p.presentation_inner_gap β P hP)) hnear

end TuranUniversality.StructuralThree.ClockedFixedParameters
