module

public import TuranUniversality.Hypergraph.WeightTransport
public import TuranUniversality.Hypergraph.Restriction

/-! # Recovering literal edges from their finite weighted polynomial -/

@[expose] public section

namespace TuranUniversality

open scoped BigOperators

universe u v
variable {V : Type u} [DecidableEq V]

namespace RGraph

variable {r : ℕ}

theorem edgePolynomial_indicator (G : RGraph V r) (e : Finset V) (he : e.card = r) :
    G.edgePolynomial (fun a => if a ∈ e then 1 else 0) =
      if e ∈ G.edges then 1 else 0 := by
  classical
  have hz (d : Finset V) (hd : d ∈ G.edges) (hne : d ≠ e) :
      (∏ a ∈ d, (if a ∈ e then (1 : ℝ) else 0)) = 0 := by
    have hn : ¬ d ⊆ e := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [he, G.uniform d hd]))
    obtain ⟨a, had, hae⟩ := Finset.not_subset.mp hn
    exact Finset.prod_eq_zero had (by simp [hae])
  by_cases h : e ∈ G.edges
  · rw [edgePolynomial, Finset.sum_eq_single e]
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun a ha => ite_eq_left ha
    · intro d hd hde
      exact hz d hd hde
    · exact fun hn => (hn h).elim
  · rw [ite_eq_right h, edgePolynomial]
    exact Finset.sum_eq_zero fun d hd => hz d hd (fun heq => h (heq ▸ hd))

/-- Equal polynomials on arbitrary real weights determine every edge,
without either graph being assumed to contain the other. -/
theorem eq_of_all_edgePolynomial_eq (G H : RGraph V r)
    (h : ∀ x : V → ℝ, G.edgePolynomial x = H.edgePolynomial x) : G = H := by
  apply RGraph.ext
  ext e
  by_cases he : e.card = r
  · have hh := h (fun a => if a ∈ e then 1 else 0)
    rw [G.edgePolynomial_indicator e he, H.edgePolynomial_indicator e he] at hh
    by_cases hg : e ∈ G.edges <;> by_cases hk : e ∈ H.edges <;> simp_all
  · exact ⟨fun hg => (he (G.uniform e hg)).elim,
      fun hk => (he (H.uniform e hk)).elim⟩

end RGraph

variable {W : Type v} [Fintype V] [DecidableEq W] [Fintype W]

omit [DecidableEq V] [Fintype W] in
theorem pushWeights_eq_zero_of_not_range (f : V → W) (x : V → ℝ) (w : W)
    (hw : w ∉ Set.range f) : pushWeights f x w = 0 := by
  unfold pushWeights
  apply Finset.sum_eq_zero
  intro v _
  simp [show f v ≠ w from fun h => hw ⟨v,h⟩]

end TuranUniversality
