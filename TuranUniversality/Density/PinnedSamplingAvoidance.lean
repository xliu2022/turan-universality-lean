module

public import TuranUniversality.Density.PinnedSampling

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Pinned replacement sampling outside a prescribed vertex set

The forbidden sample vertices and the vertices used for pinned replacements
are independent finite sets. A coordinate-hit cost accounts for avoidance,
and the existing pinned-failure cost accounts for all replacement defects.
The proof uses a single finite union bound; no independence between bad
events, no support assumption on the test, and no injectivity assumption
are needed.

The defect graph is independent of the sampled host graph. In particular,
one may take the defect graph to be the difference between a canonical
completion and the original graph while still avoiding vertices at which
replacement links must be controlled.
-/

open scoped BigOperators

namespace TuranUniversality

namespace Density

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The marginal of one coordinate of an independent probability sample. -/
theorem weightedMean_eval (x : V → ℝ) (hx : ∑ v, x v = 1)
    (a : U) (F : V → ℝ) :
    weightedMean x (fun f : U → V => F (f a)) = ∑ v, x v * F v := by
  classical
  let i : Fin 1 → U := fun _ => a
  have hi : Function.Injective i := fun _ _ _ => Subsingleton.elim _ _
  calc
    _ = weightedMean x (fun f : Fin 1 → V => F (f 0)) := by
      simpa only [Function.comp_apply, i] using
        weightedMean_restrict_injective x hx i hi (fun f : Fin 1 → V => F (f 0))
    _ = _ := by
      unfold weightedMean
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) V)
      intro f
      simp [productWeight, Equiv.funUnique, Equiv.piUnique]

/-- Number of sample coordinates landing in the prescribed forbidden set. -/
noncomputable def sampleHitCost (Y : Finset V) (f : U → V) : ℝ :=
  ∑ a : U, if f a ∈ Y then 1 else 0

omit [DecidableEq U] [Fintype V] in
theorem sampleHitCost_nonneg (Y : Finset V) (f : U → V) :
    0 ≤ sampleHitCost Y f := by
  classical
  unfold sampleHitCost
  positivity

omit [DecidableEq U] [Fintype V] in
theorem one_le_sampleHitCost_of_mem (Y : Finset V) (f : U → V)
    (a : U) (ha : f a ∈ Y) : 1 ≤ sampleHitCost Y f := by
  classical
  simpa only [sampleHitCost, ha, ite_true] using Finset.single_le_sum
    (f := fun b : U => if f b ∈ Y then (1 : ℝ) else 0)
    (fun _ _ => by positivity) (Finset.mem_univ a)

theorem weightedMean_sampleHitCost (x : V → ℝ) (hx : ∑ v, x v = 1)
    (Y : Finset V) :
    weightedMean x (sampleHitCost (U := U) Y) =
      (Fintype.card U : ℝ) * ∑ v ∈ Y, x v := by
  classical
  unfold sampleHitCost
  rw [weightedMean_sum]
  calc
    _ = ∑ _a : U, ∑ v, x v * (if v ∈ Y then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      exact weightedMean_eval x hx a (fun v => if v ∈ Y then (1 : ℝ) else 0)
    _ = _ := by simp [mul_ite]

end Density

namespace RGraph

open Density

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {r : ℕ}

theorem one_le_pinnedFailureCost_of_mem [Fintype U]
    (J : RGraph U r) (D : RGraph V r) (S : Finset V) (f : U → V)
    (y : V) (hy : y ∈ S) (a : U) (e : Finset U) (he : e ∈ J.edges)
    (ha : a ∈ e) (hm : e.image (Function.update f a y) ∈ D.edges) :
    1 ≤ pinnedFailureCost J D S f := by
  classical
  have h1 : (1 : ℝ) ≤ ∑ d ∈ J.edges,
      if a ∈ d ∧ d.image (Function.update f a y) ∈ D.edges then 1 else 0 := by
    simpa only [ha, hm, and_self, ite_true] using Finset.single_le_sum
      (f := fun d : Finset U => if a ∈ d ∧
        d.image (Function.update f a y) ∈ D.edges then (1 : ℝ) else 0)
      (fun _ _ => by positivity) he
  have h2 := Finset.single_le_sum
    (f := fun a : U => ∑ d ∈ J.edges,
      if a ∈ d ∧ d.image (Function.update f a y) ∈ D.edges then (1 : ℝ) else 0)
    (fun _ _ => by positivity) (Finset.mem_univ a)
  have h3 := Finset.single_le_sum
    (f := fun y : V => ∑ a : U, ∑ d ∈ J.edges,
      if a ∈ d ∧ d.image (Function.update f a y) ∈ D.edges then (1 : ℝ) else 0)
    (fun _ _ => by positivity) hy
  exact h1.trans (h2.trans h3)

/-- A positive density budget yields a homomorphism outside `Y` for which
every replacement by a vertex of `S` avoids the arbitrary defect graph `D`. -/
theorem exists_hom_avoiding_pinned_edges_and_vertices [Fintype U] [Fintype V]
    (J : RGraph U r) (G D : RGraph V r) (S Y : Finset V)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ S, D.linkPolynomial x y ≤ ε)
    (hpos : (Fintype.card U : ℝ) * (∑ v ∈ Y, x v) +
      (S.card : ℝ) * Fintype.card U * J.edges.card * (r - 1).factorial * ε <
        J.weightedHomDensity G x) :
    ∃ f : U → V, J.IsHom G f ∧ (∀ a, f a ∉ Y) ∧
      ∀ y ∈ S, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ D.edges := by
  classical
  by_contra hn
  have hpoint (f : U → V) : J.homIndicator G f ≤
      sampleHitCost Y f + pinnedFailureCost J D S f := by
    by_cases hf : J.IsHom G f
    · rw [J.homIndicator_of_hom G hf]
      by_cases hav : ∀ a, f a ∉ Y
      · by_cases hp : ∀ y ∈ S, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
            e.image (Function.update f a y) ∉ D.edges
        · exact False.elim (hn ⟨f, hf, hav, hp⟩)
        · push Not at hp
          obtain ⟨y, hy, a, e, he, ha, hm⟩ := hp
          exact (one_le_pinnedFailureCost_of_mem J D S f y hy a e he ha hm).trans
            (le_add_of_nonneg_left (sampleHitCost_nonneg Y f))
      · push Not at hav
        obtain ⟨a, ha⟩ := hav
        exact (one_le_sampleHitCost_of_mem Y f a ha).trans
          (le_add_of_nonneg_right (pinnedFailureCost_nonneg J D S f))
    · rw [J.homIndicator_of_not_hom G hf]
      exact add_nonneg (sampleHitCost_nonneg Y f) (pinnedFailureCost_nonneg J D S f)
  have hm := weightedMean_mono x hx.1 hpoint
  rw [weightedMean_add, weightedMean_sampleHitCost x hx.2] at hm
  exact (not_le_of_gt hpos) (hm.trans (add_le_add le_rfl
    (weightedMean_pinnedFailureCost_le J D S x hx ε hlink)))

/-- The completion-minus-original specialization retains actual avoidance. -/
theorem exists_hom_avoiding_pinned_difference_and_vertices [Fintype U] [Fintype V]
    (J : RGraph U r) (G H : RGraph V r) (S Y : Finset V)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ S, (H.edgeDifference G).linkPolynomial x y ≤ ε)
    (hpos : (Fintype.card U : ℝ) * (∑ v ∈ Y, x v) +
      (S.card : ℝ) * Fintype.card U * J.edges.card * (r - 1).factorial * ε <
        J.weightedHomDensity G x) :
    ∃ f : U → V, J.IsHom G f ∧ (∀ a, f a ∉ Y) ∧
      ∀ y ∈ S, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ (H.edgeDifference G).edges :=
  J.exists_hom_avoiding_pinned_edges_and_vertices G (H.edgeDifference G) S Y x hx ε
    hlink hpos

/-- Pair coverage turns the sampled homomorphism into an embedded frame. -/
theorem exists_embedding_avoiding_pinned_difference_and_vertices
    [Fintype U] [Fintype V]
    (J : RGraph U r) (hJ : J.CoversPairs) (G H : RGraph V r) (S Y : Finset V)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ε : ℝ)
    (hlink : ∀ y ∈ S, (H.edgeDifference G).linkPolynomial x y ≤ ε)
    (hpos : (Fintype.card U : ℝ) * (∑ v ∈ Y, x v) +
      (S.card : ℝ) * Fintype.card U * J.edges.card * (r - 1).factorial * ε <
        J.weightedHomDensity G x) :
    ∃ f : U → V, J.IsEmbedding G f ∧ (∀ a, f a ∉ Y) ∧
      ∀ y ∈ S, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ (H.edgeDifference G).edges := by
  obtain ⟨f, hf, hav, hp⟩ :=
    J.exists_hom_avoiding_pinned_difference_and_vertices G H S Y x hx ε hlink hpos
  exact ⟨f, ⟨hJ.hom_injective hf, hf⟩, hav, hp⟩

/-- Under uniform vertex sampling, the avoidance cost is exactly
`|U| * |Y| / |V|`, with no asymptotic error term. -/
theorem exists_hom_avoiding_pinned_difference_and_vertices_uniform
    [Fintype U] [Fintype V]
    (J : RGraph U r) (G H : RGraph V r) (S Y : Finset V)
    (hn : 0 < Fintype.card V) (ε : ℝ)
    (hlink : ∀ y ∈ S, (H.edgeDifference G).linkPolynomial
      (fun _ : V => (Fintype.card V : ℝ)⁻¹) y ≤ ε)
    (hpos : (Fintype.card U : ℝ) * ((Y.card : ℝ) / Fintype.card V) +
      (S.card : ℝ) * Fintype.card U * J.edges.card * (r - 1).factorial * ε <
        J.homDensity G) :
    ∃ f : U → V, J.IsHom G f ∧ (∀ a, f a ∉ Y) ∧
      ∀ y ∈ S, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ (H.edgeDifference G).edges := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hx : ProbabilityWeights (fun _ : V => (Fintype.card V : ℝ)⁻¹) := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
    simp [hn0]
  apply J.exists_hom_avoiding_pinned_difference_and_vertices G H S Y _ hx ε hlink
  simpa only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    weightedHomDensity_uniform] using hpos

/-- A replacement that is legal in a completion and avoids its missing
edges is already a homomorphism into the original graph. -/
theorem IsHom.update_of_avoiding_difference
    {J : RGraph U r} {G H : RGraph V r} {f : U → V}
    (hf : J.IsHom G f) (a : U) (y : V)
    (hH : J.IsHom H (Function.update f a y))
    (hav : ∀ e ∈ J.edges, a ∈ e →
      e.image (Function.update f a y) ∉ (H.edgeDifference G).edges) :
    J.IsHom G (Function.update f a y) := by
  intro e he
  by_cases ha : a ∈ e
  · by_contra hn
    exact hav e he ha (Finset.mem_sdiff.mpr ⟨hH e he, hn⟩)
  · have him : e.image (Function.update f a y) = e.image f := by
      apply Finset.image_congr
      intro u hu
      have hua : u ≠ a := by
        intro h
        subst u
        exact ha hu
      exact Function.update_of_ne hua y f
    rw [him]
    exact hf e he

end RGraph
end TuranUniversality
