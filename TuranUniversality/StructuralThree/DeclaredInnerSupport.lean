module

public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # Actual inner edges supported on declared vertices

The support is the concrete finite set of left-summand vertices. Its support
condition makes the polynomial independent of all ambiguous weights and
allows normalization using precisely the declared mass.
-/

namespace TuranUniversality.StructuralThree.DeclaredInnerSupport

open scoped BigOperators

universe u v

variable {Declared : Type u} {Amb : Type v}
  [Fintype Declared] [DecidableEq Declared] [DecidableEq Amb]

def vertices : Finset (Declared ⊕ Amb) :=
  Finset.univ.image (Sum.inl : Declared → Declared ⊕ Amb)

def Supported {r : ℕ} (J : RGraph (Declared ⊕ Amb) r) : Prop :=
  ∀ e ∈ J.edges, e ⊆ vertices

theorem edgePolynomial_eq {r : ℕ} (J : RGraph (Declared ⊕ Amb) r) (hJ : Supported J)
    (x : Declared → ℝ) (a b : Amb → ℝ) :
    J.edgePolynomial (Sum.elim x a) = J.edgePolynomial (Sum.elim x b) := by
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro v hv
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (hJ e he hv)
  rfl

theorem edgePolynomial_scale {r : ℕ} (J : RGraph (Declared ⊕ Amb) r)
    (hJ : Supported J) (x : Declared → ℝ) (a : Amb → ℝ) (c : ℝ) :
    J.edgePolynomial (Sum.elim (fun d => c * x d) a) =
      c ^ r * J.edgePolynomial (Sum.elim x (fun _ => 0)) := by
  unfold RGraph.edgePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  calc
    (∏ v ∈ e, Sum.elim (fun d => c * x d) a v) =
        ∏ v ∈ e, c * Sum.elim x (fun _ : Amb => 0) v := by
      apply Finset.prod_congr rfl
      intro v hv
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (hJ e he hv)
      rfl
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, J.uniform e he]

theorem innerMass_eq (x : Declared → ℝ) (a : Amb → ℝ) :
    innerMass vertices (Sum.elim x a) = ∑ d, x d := by
  unfold innerMass vertices
  rw [Finset.sum_image]
  · rfl
  · intro d _ e _ h
    exact Sum.inl.inj h

variable [Fintype Amb]

/-- The actual inner Lagrangian, including its factorial normalization,
bounds the reward by the cube of the declared mass alone. -/
theorem edgePolynomial_le_reward (J : RGraph (Declared ⊕ Amb) 3) (hJ : Supported J)
    (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hx : ∀ d, 0 ≤ x d) (hlag : J.lagrangian ≤ 6 * u) :
    J.edgePolynomial (Sum.elim x a) ≤ u * (∑ d, x d) ^ 3 := by
  have hnorm := normalized_edgePolynomial_three_le_lagrangian_mass J vertices hJ
    (Sum.elim x a) (fun v hv => by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
      exact hx d)
  rw [innerMass_eq] at hnorm
  have hmass : 0 ≤ (∑ d, x d) ^ 3 := pow_nonneg (Finset.sum_nonneg fun d _ => hx d) 3
  have hbound := mul_le_mul_of_nonneg_right hlag hmass
  nlinarith

end TuranUniversality.StructuralThree.DeclaredInnerSupport
