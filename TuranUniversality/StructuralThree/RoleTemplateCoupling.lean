module

public import TuranUniversality.StructuralThree.RoleTemplateWeights

@[expose] public section

/-! # Coupling a genuine role template to product-label substitutions

The entire original inner graph is retained by the coupling.  Its only
errors are repeated original vertices in repeatable outer roles and
collisions of the independent auxiliary labels.
-/

namespace TuranUniversality.StructuralThree.RoleTemplateCoupling

open Density RoleTemplateGraph RoleTemplateWeights WeightedRestrictedCollisions
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w t
variable {Roles : Type u} {U : Type v} {V : Type w} {Z : Type t}
  [Fintype Roles] [DecidableEq Roles] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]

omit [DecidableEq V] [DecidableEq Z] in
theorem source_mean (x a : V → ℝ) (b : Z → ℝ) (ha : ∑ v, a v = 1) (hb : ∑ k, b k = 1)
    (F : (U → V) → ℝ) :
    weightedMean (jointWeight x a b) (fun f : U → V × (V × Z) => F (fun u => (f u).1)) =
      weightedMean x F := by
  change weightedMean (fun p : V × (V × Z) => x p.1*(a p.2.1*b p.2.2)) _ = _
  rw [weightedMean_product_three]
  simp only [weightedMean_const b hb,weightedMean_const a ha]

omit [DecidableEq V] [DecidableEq Z] in
theorem label_mean (x a : V → ℝ) (b : Z → ℝ) (hx : ∑ v, x v = 1) (ha : ∑ v, a v = 1)
    (F : (U → Z) → ℝ) :
    weightedMean (jointWeight x a b) (fun f : U → V × (V × Z) => F (fun u => (f u).2.2)) =
      weightedMean b F := by
  change weightedMean (fun p : V × (V × Z) => x p.1*(a p.2.1*b p.2.2)) _ = _
  rw [weightedMean_product_three]
  simp only [weightedMean_const a ha,weightedMean_const x hx]

theorem coordinate_coupling_error (P : FiniteRolePattern Roles 3) (o : Roles)
    (D : Finset Roles) (hD : RepeatOnly P D) (ρ : V → Roles) (J : RGraph V 3)
    (H : RGraph U 3) (x a : V → ℝ) (b : Z → ℝ)
    (hx : ProbabilityWeights x) (ha : ProbabilityWeights a) (hb : ProbabilityWeights b)
    (hpayload : ∀ v, (if ρ v = o then x v else 0) = pushforwardWeight ρ x o * a v) :
    |H.weightedHomDensity (graph P o ρ J) x -
      H.weightedHomDensity (RoleSubstitution.graph P o (J.inverseImage (Prod.fst : V × Z → V)))
        (fun p => pushforwardWeight ρ x p.1 * (a p.2.1*b p.2.2))| ≤
      (Fintype.card U : ℝ)^2 * (squareMass (collisionSet ρ D) x + ∑ k, (b k)^2) := by
  let μ := jointWeight x a b
  let T := RoleSubstitution.graph P o (J.inverseImage (Prod.fst : V × Z → V))
  let A : (U → V × (V × Z)) → ℝ := fun f => H.homIndicator (graph P o ρ J) (fun u => (f u).1)
  let B : (U → V × (V × Z)) → ℝ := fun f => H.homIndicator T (couplingMap ρ o ∘ f)
  let C : (U → V × (V × Z)) → ℝ := fun f =>
    truth (Collision (collisionSet ρ D) (fun u => (f u).1))
  let L : (U → V × (V × Z)) → ℝ := fun f => truth (¬ Function.Injective (fun u => (f u).2.2))
  have hμ : ProbabilityWeights μ := joint_probability x a b hx ha hb
  have hA : weightedMean μ A = H.weightedHomDensity (graph P o ρ J) x :=
    source_mean x a b ha.2 hb.2 _
  have hB : weightedMean μ B = H.weightedHomDensity T
      (fun p => pushforwardWeight ρ x p.1 * (a p.2.1*b p.2.2)) := by
    change weightedMean μ (fun f => H.homIndicator T (couplingMap ρ o ∘ f)) = _
    rw [weightedMean_pushforward,pushforward_joint ρ o x a b ha.2 hpayload]
    rfl
  have hC : weightedMean μ C = weightedMean x (fun f : U → V => truth (Collision (collisionSet ρ D) f)) :=
    source_mean x a b ha.2 hb.2 (fun f : U → V => truth (Collision (collisionSet ρ D) f))
  have hL : weightedMean μ L = weightedMean b (fun f : U → Z => truth (¬ Function.Injective f)) :=
    label_mean x a b hx.2 ha.2 (fun f : U → Z => truth (¬ Function.Injective f))
  have hpoint (f : U → V × (V × Z)) : |A f-B f| ≤ C f+L f := by
    have hdiff : |A f-B f| ≤ 1 := by
      have hA₀ : 0 ≤ A f := H.homIndicator_nonneg _ _
      have hA₁ : A f ≤ 1 := H.homIndicator_le_one _ _
      have hB₀ : 0 ≤ B f := H.homIndicator_nonneg _ _
      have hB₁ : B f ≤ 1 := H.homIndicator_le_one _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    by_cases hc : Collision (collisionSet ρ D) (fun u => (f u).1)
    · have hC' : C f = 1 := by simp only [C,hc,truth_true]
      have hL' : 0 ≤ L f := truth_nonneg _
      rw [hC']
      linarith
    · by_cases hl : Function.Injective (fun u => (f u).2.2)
      · have hi := coupling_isHom_iff P o D hD ρ J H f hl hc
        have he : A f = B f := by
          simp only [A,B,T,RGraph.homIndicator,hi]
        rw [he,sub_self,abs_zero]
        exact add_nonneg (truth_nonneg _) (truth_nonneg _)
      · simpa only [C,L,hc,hl,not_false_eq_true,truth_false,truth_true,zero_add] using hdiff
  have hdiff : |weightedMean μ A-weightedMean μ B| ≤
      (Fintype.card U : ℝ)^2 * (squareMass (collisionSet ρ D) x + ∑ k, (b k)^2) := by
    calc
      _ ≤ weightedMean μ (fun f => |A f-B f|) := weightedMean_abs_sub_le μ hμ.1 A B
      _ ≤ weightedMean μ (fun f => C f+L f) := weightedMean_mono μ hμ.1 hpoint
      _ = weightedMean x (fun f : U → V => truth (Collision (collisionSet ρ D) f)) +
          weightedMean b (fun f : U → Z => truth (¬ Function.Injective f)) := by
        rw [weightedMean_add,hC,hL]
      _ ≤ (Fintype.card U : ℝ)^2*squareMass (collisionSet ρ D) x +
          (Fintype.card U : ℝ)^2*(∑ k, (b k)^2) :=
        add_le_add (collision_le (collisionSet ρ D) x hx) (weightedMean_collision_le b hb)
      _ = _ := by ring
  simpa only [hA,hB,T] using hdiff

end TuranUniversality.StructuralThree.RoleTemplateCoupling
