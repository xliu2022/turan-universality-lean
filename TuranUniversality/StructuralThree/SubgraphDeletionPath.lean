module

public import TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
public import TuranUniversality.StructuralThree.GraphDeletionDerivative

@[expose] public section

/-! # The deletion path of an actual subgraph

The graph, its derivative, and its ambiguous marginal use its own finite edge
set. The completed model supplies an exact cubic marginal; no missing edge is
silently restored in the subgraph score or in its deleted endpoint.
-/

namespace TuranUniversality.StructuralThree.PhysicalDeletionPolynomial

open scoped BigOperators

universe u v w t c a

variable {Roots : Type u} {Declared : Type t} {Amb : Type a}

/-- Only the actual ambiguous vertices are tagged for removal. -/
def ambiguousTag : Roots ⊕ (Declared ⊕ Amb) → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

theorem graphWeights_eq_pathWeights (z : Roots → ℝ) (x : Declared → ℝ)
    (b : Amb → ℝ) (ρ : ℝ) :
    GraphDeletionDerivative.weights (fun v => ambiguousTag v = true)
      (Sum.elim z (Sum.elim x b)) ρ = pathWeights z x b ρ := by
  funext v
  rcases v with r | d
  · simp [GraphDeletionDerivative.weights, ambiguousTag, pathWeights]
  · rcases d with d | i <;>
      simp [GraphDeletionDerivative.weights, ambiguousTag, pathWeights]

theorem baseWeights_nonneg (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i) :
    ∀ v, 0 ≤ Sum.elim z (Sum.elim x b) v := by
  rintro (r | (d | i))
  · exact hz r
  · exact hx d
  · exact hb i

variable [DecidableEq Roots] [DecidableEq Declared] [DecidableEq Amb]

/-- The actual subgraph polynomial on the specified deletion path. -/
noncomputable def subgraphScore (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) : ℝ :=
  G.edgePolynomial (pathWeights z x b ρ)

/-- The derivative over the actual edge set of the subgraph. -/
noncomputable def subgraphSlope (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) : ℝ :=
  GraphDeletionDerivative.slope G (fun v => ambiguousTag v = true)
    (Sum.elim z (Sum.elim x b)) ρ

/-- The ambiguous derivative incidences of the actual subgraph. -/
noncomputable def subgraphMarginal (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) : ℝ :=
  GraphDeletionDerivative.marginal G (fun v => ambiguousTag v = true)
    (Sum.elim z (Sum.elim x b)) ρ

theorem subgraphScore_eq_value (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) :
    subgraphScore G z x b ρ = GraphDeletionDerivative.value G
      (fun v => ambiguousTag v = true) (Sum.elim z (Sum.elim x b)) ρ := by
  simp only [GraphDeletionDerivative.value, graphWeights_eq_pathWeights, subgraphScore]

theorem hasDerivAt_subgraphScore (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) :
    HasDerivAt (subgraphScore G z x b) (subgraphSlope G z x b ρ) ρ := by
  have heq : subgraphScore G z x b = GraphDeletionDerivative.value G
      (fun v => ambiguousTag v = true) (Sum.elim z (Sum.elim x b)) := by
    funext t
    exact subgraphScore_eq_value G z x b t
  rw [heq]
  exact GraphDeletionDerivative.hasDerivAt_value G (fun v => ambiguousTag v = true)
    (Sum.elim z (Sum.elim x b)) ρ

theorem subgraph_euler (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) :
    (1 - ρ) * subgraphSlope G z x b ρ =
      subgraphMarginal G z x b ρ - 3 * subgraphScore G z x b ρ := by
  simpa only [subgraphSlope, subgraphMarginal, subgraphScore_eq_value, Nat.cast_ofNat] using
    GraphDeletionDerivative.euler_identity G (fun v => ambiguousTag v = true)
      (Sum.elim z (Sum.elim x b)) ρ

theorem subgraphScore_mono (G H : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (hsub : G.edges ⊆ H.edges) (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (ρ : ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : subgraphScore G z x b ρ ≤ subgraphScore H z x b ρ := by
  simpa only [subgraphScore_eq_value] using
    GraphDeletionDerivative.value_mono G H hsub (fun v => ambiguousTag v = true)
      (Sum.elim z (Sum.elim x b)) ρ (baseWeights_nonneg z x b hz hx hb) hρ0 hρ1

theorem subgraphMarginal_mono (G H : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (hsub : G.edges ⊆ H.edges) (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (ρ : ℝ) (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    subgraphMarginal G z x b ρ ≤ subgraphMarginal H z x b ρ :=
  GraphDeletionDerivative.marginal_mono G H hsub (fun v => ambiguousTag v = true)
    (Sum.elim z (Sum.elim x b)) ρ (baseWeights_nonneg z x b hz hx hb) hρ0 hρ1

variable {Kinds : Type v} {Modules : Type w} {Components : Type c}
  [Fintype Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Fintype Declared] [Fintype Amb]
  [Fintype Components] {S : ScalarData Roots Kinds Modules}

omit [Fintype Modules] [DecidableEq Modules] in
theorem subgraphScore_completion (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ) :
    subgraphScore (AmbiguousModel.model P I J).toRGraph z x b ρ = score P I J z x b ρ := rfl

theorem subgraphSlope_completion (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : DeclaredInnerSupport.Supported J) (hsum : (∑ i, b i) = 1) :
    subgraphSlope (AmbiguousModel.model P I J).toRGraph z x b ρ =
      AmbiguityDeletion.cubicSlope (coefficientA P J z x) (coefficientB S I z x b)
        (coefficientC z b) 0 ρ :=
  (hasDerivAt_subgraphScore (AmbiguousModel.model P I J).toRGraph z x b ρ).unique
    (hasDerivAt_score P I J z x b ρ hJ hsum)

/-- The marginal of the completed graph is the actual cubic marginal,
obtained by uniqueness of the derivative and the two Euler identities. -/
theorem subgraphMarginal_completion (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hJ : DeclaredInnerSupport.Supported J) (hsum : (∑ i, b i) = 1) :
    subgraphMarginal (AmbiguousModel.model P I J).toRGraph z x b ρ =
      AmbiguityDeletion.cubicMarginal (coefficientB S I z x b) (coefficientC z b) 0 ρ := by
  have heuler := subgraph_euler (AmbiguousModel.model P I J).toRGraph z x b ρ
  rw [subgraphSlope_completion P I J z x b ρ hJ hsum, subgraphScore_completion,
    score_eq_cubic P I J z x b ρ hJ hsum] at heuler
  linarith only [heuler, AmbiguityDeletion.cubic_euler (coefficientA P J z x)
    (coefficientB S I z x b) (coefficientC z b) 0 ρ]

end TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
