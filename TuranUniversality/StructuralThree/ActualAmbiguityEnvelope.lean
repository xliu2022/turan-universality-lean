module

public import TuranUniversality.StructuralThree.AmbiguousPairs
public import TuranUniversality.StructuralThree.ActualCodeCompletion
public import TuranUniversality.StructuralThree.GeneralAmbiguityDeletion
public import TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
public import TuranUniversality.Uniformity.MassOptimization

@[expose] public section

/-! # An ambiguity envelope retaining the actual declared graph

The retained coefficient is the score of the original graph with ambiguous
weights set to zero. Only mixed pairs and ambiguous two-root links are
bounded above. No saturated presentation, legal completion, or choice of a
type for an ambiguous vertex is needed.
-/

namespace TuranUniversality.StructuralThree.ActualAmbiguityEnvelope

open scoped BigOperators
open Weighted AmbiguityDeletion AmbiguityHomogeneity

universe u v w a

variable {Declared : Type w} {Amb : Type a}
  [Fintype Declared] [DecidableEq Declared] [Fintype Amb] [DecidableEq Amb]

/-- Setting the ambiguous weights to zero preserves every wholly retained
pair. The remaining actual pair weights are bounded by all mixed pairs. -/
theorem pair_weight_le (L : Finset (Finset (Declared ⊕ Amb)))
    (hL : ∀ p ∈ L, p.card = 2) (x : Declared → ℝ) (a : Amb → ℝ)
    (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) :
    (∑ p ∈ L, ∏ v ∈ p, Sum.elim x a v) ≤
      (∑ p ∈ L, ∏ v ∈ p, Sum.elim x (fun _ => 0) v) +
        (∑ d, x d) * (∑ b, a b) + (∑ b, a b)^2 / 2 := by
  let W : Finset (Declared ⊕ Amb) → ℝ := fun p => ∏ v ∈ p, Sum.elim x a v
  let W₀ : Finset (Declared ⊕ Amb) → ℝ :=
    fun p => ∏ v ∈ p, Sum.elim x (fun _ => 0) v
  have hW (p : Finset (Declared ⊕ Amb)) : 0 ≤ W p := by
    apply Finset.prod_nonneg
    intro v _
    cases v with
    | inl d => exact hx d
    | inr b => exact ha b
  have hW₀ (p : Finset (Declared ⊕ Amb)) : 0 ≤ W₀ p := by
    apply Finset.prod_nonneg
    intro v _
    cases v with
    | inl d => exact hx d
    | inr b => exact le_rfl
  have hterm (p : Finset (Declared ⊕ Amb)) (hp : p ∈ L) :
      W p ≤ W₀ p + if p ∈ AmbiguousPairs.mixedPairs Declared Amb then W p else 0 := by
    by_cases hm : p ∈ AmbiguousPairs.mixedPairs Declared Amb
    · simp only [hm, ite_true]
      linarith [hW₀ p]
    · have he : p.toRight = ∅ := by
        by_contra hn
        exact hm ((AmbiguousPairs.mem_mixedPairs_iff p).mpr
          ⟨hL p hp, Finset.nonempty_iff_ne_empty.mpr hn⟩)
      have hsame : W p = W₀ p := by
        apply Finset.prod_congr rfl
        intro v hv
        cases v with
        | inl d => rfl
        | inr b =>
          have hb : b ∈ p.toRight := Finset.mem_toRight.mpr hv
          simp only [he, Finset.notMem_empty] at hb
      simp only [hm, ite_false, add_zero, hsame, le_refl]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hmixed : (∑ p ∈ L, if p ∈ AmbiguousPairs.mixedPairs Declared Amb then W p else 0) ≤
      ∑ p ∈ AmbiguousPairs.mixedPairs Declared Amb, W p := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · exact fun p _ _ => hW p
  have hbound := AmbiguousPairs.mixedPairs_weight_le x a
  change (∑ p ∈ AmbiguousPairs.mixedPairs Declared Amb, W p) ≤ _ at hbound
  dsimp only [W, W₀] at hsum
  linarith

variable {Roots : Type u} {Kinds : Type v}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]

omit [Fintype Declared] [Fintype Amb] in
/-- The two code decoders agree on the literal source graph. -/
theorem candidates_eq (C : CodeSystem Roots Kinds)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3) (d : Declared ⊕ Amb) :
    C.candidates (RootedModel.ofRGraph G) d =
      GuardedRootCode.candidates (codePairs C) G d := by
  rw [← CodeCandidates.matching_candidates_eq]
  exact ActualCodeCompletion.candidates_bridge (codePairs C) G d

/-- Raw envelope for an actual outer graph, preserving its exact score on
the retained carrier instead of replacing it by a physical completion. -/
theorem edgePolynomial_le (C : CodeSystem Roots Kinds)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs C) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b) :
    G.edgePolynomial (Sum.elim z (Sum.elim x a)) ≤
      G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) +
      ambiguityCap z * (∑ b, a b) +
      rootMass z * ((∑ d, x d) * (∑ b, a b) + (∑ b, a b)^2 / 2) := by
  let M := RootedModel.ofRGraph G
  have hroot : (∑ b, a b * ∑ p ∈ M.rootLink (Sum.inr b), ∏ r ∈ p, z r) ≤
      ambiguityCap z * (∑ b, a b) := by
    calc
      _ ≤ ∑ b, a b * ambiguityCap z := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ (ha b)
        apply actual_ambiguous_rootLink_le_cap C M z (Sum.inr b) hq hz
        simpa only [CodeSystem.Ambiguous, M, candidates_eq] using hamb b
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hdata : (∑ r, z r * ∑ p ∈ M.dataLink r, ∏ d ∈ p, Sum.elim x a d) ≤
      (∑ r, z r * ∑ p ∈ M.dataLink r,
        ∏ d ∈ p, Sum.elim x (fun _ => 0) d) +
      rootMass z * ((∑ d, x d) * (∑ b, a b) + (∑ b, a b)^2 / 2) := by
    calc
      _ ≤ ∑ r, z r * ((∑ p ∈ M.dataLink r,
          ∏ d ∈ p, Sum.elim x (fun _ => 0) d) +
          ((∑ d, x d) * (∑ b, a b) + (∑ b, a b)^2 / 2)) := by
        apply Finset.sum_le_sum
        intro r _
        apply mul_le_mul_of_nonneg_left _ (hz r)
        simpa only [add_assoc] using pair_weight_le (M.dataLink r) (M.dataLink_uniform r) x a hx ha
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, rootMass]
  have hzero : M.dataTriples = ∅ :=
    ActualRootedLinks.isOuter_iff_dataTriples_empty G |>.mp houter
  have hpoly := M.edgePolynomial_links z (Sum.elim x a)
  have hret := M.edgePolynomial_links z (Sum.elim x (fun _ : Amb => 0))
  rw [RootedModel.toRGraph_ofRGraph] at hpoly hret
  simp only [hzero, Finset.sum_empty, add_zero, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero] at hpoly hret
  rw [hpoly, hret]
  linarith

omit [Fintype Declared] [Fintype Amb] [Fintype Roots] in
/-- The retained score on the normalized deletion path is its original
actual coefficient times the retained-mass cube. -/
theorem retained_scale (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (z : Roots → ℝ) (x : Declared → ℝ) (c : ℝ) :
    G.edgePolynomial (Sum.elim (fun r => c*z r)
      (Sum.elim (fun d => c*x d) (fun _ => 0))) =
      c^3 * G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))) := by
  have heq : Sum.elim (fun r => c*z r) (Sum.elim (fun d => c*x d) (fun _ : Amb => 0)) =
      fun v => c * Sum.elim z (Sum.elim x (fun _ => 0)) v := by
    funext v
    rcases v with r | (d | b) <;> simp
  rw [heq, RGraph.edgePolynomial_scale]

/-- The capped polynomial has the *actual* retained score as its constant
coefficient. It is an upper envelope only; no added edge is declared legal. -/
theorem path_score_le_cubic (C : CodeSystem Roots Kinds)
    (G : RGraph (Roots ⊕ (Declared ⊕ Amb)) 3)
    (houter : RootShadow.IsOuter G)
    (hamb : ∀ b, 2 ≤ (GuardedRootCode.candidates (codePairs C) G (Sum.inr b)).card)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (ρ : ℝ)
    (hq : 0 < Fintype.card Roots)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ i, 0 ≤ b i)
    (hsum : (∑ i, b i) = 1) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    G.edgePolynomial (PhysicalDeletionPolynomial.pathWeights z x b ρ) ≤
      cubic (G.edgePolynomial (Sum.elim z (Sum.elim x (fun _ => 0))))
        (ambiguityCap z + rootMass z * ∑ d, x d) (rootMass z) 0 ρ := by
  have hc : 0 ≤ 1-ρ := sub_nonneg.mpr hρ.2
  have h := edgePolynomial_le C G houter hamb
    (fun r => (1-ρ)*z r) (fun d => (1-ρ)*x d) (fun i => ρ*b i) hq
    (fun r => mul_nonneg hc (hz r)) (fun d => mul_nonneg hc (hx d))
    (fun i => mul_nonneg hρ.1 (hb i))
  rw [retained_scale, ambiguityCap_scale, rootMass_scale] at h
  simp only [← Finset.mul_sum, hsum, mul_one] at h
  change G.edgePolynomial (PhysicalDeletionPolynomial.pathWeights z x b ρ) ≤ _ at h
  unfold AmbiguityDeletion.cubic
  nlinarith only [h]

end TuranUniversality.StructuralThree.ActualAmbiguityEnvelope
