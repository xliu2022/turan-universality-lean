module

public import TuranUniversality.StructuralThree.PartialRootedPresentations
public import TuranUniversality.Density.WeightedHomPushforward
public import TuranUniversality.Density.WeightedHomZeroExtension
public import TuranUniversality.Hypergraph.Lagrangian

@[expose] public section

/-! # Weights on exact partial-root presentations

An ordinary vertex retains its weight when it is classified as an assigned
root or an actual data vertex. Missing root labels receive weight zero.
This preserves total mass and the actual edge polynomial exactly. For
positive uniformity, adding only those isolated labels also preserves the
finite-graph Lagrangian, including the empty ordinary carrier. Every finite
weighted homomorphism profile is also preserved exactly.
-/

open scoped BigOperators

namespace TuranUniversality.RGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {r : ℕ}

/-- Pushforward of any probability weighting along a homomorphism gives
monotonicity of the actual finite-graph Lagrangian. -/
theorem lagrangian_le_of_hom (G : RGraph V r) (H : RGraph W r)
    (f : V → W) (hf : G.IsHom H f) : G.lagrangian ≤ H.lagrangian := by
  apply (G.lagrangian_le_iff H.lagrangian_nonneg).mpr
  intro x hx
  exact (mul_le_mul_of_nonneg_left (G.edgePolynomial_le_pushforward H f hf x hx.1)
    (Nat.cast_nonneg r.factorial)).trans
      (H.normalizedPolynomial_le_lagrangian _ (Density.pushforwardWeight_probability f x hx))

/-- An edgeless graph has Lagrangian zero, even on an empty vertex type. -/
theorem lagrangian_eq_zero_of_edges_empty (G : RGraph V r) (hG : G.edges = ∅) :
    G.lagrangian = 0 := by
  apply le_antisymm ((G.lagrangian_le_iff (le_refl 0)).mpr ?_) G.lagrangian_nonneg
  intro x _
  simp [edgePolynomial, hG]

end TuranUniversality.RGraph

namespace TuranUniversality.StructuralThree.PartialRootedWeights

open PartialRootedPresentations

universe u v
variable {Roots : Type u} {V : Type v}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq V]

/-- Assigned root values and actual data values keep their original weight;
an unassigned root label receives zero. -/
def weights (μ : Rooting Roots V) (x : V → ℝ) : Roots ⊕ Data μ → ℝ
  | Sum.inl a => (μ.val a).elim 0 x
  | Sum.inr a => x a.val

omit [DecidableEq Roots] in
@[simp] theorem weights_root (μ : Rooting Roots V) (x : V → ℝ) (a : Roots) :
    weights μ x (Sum.inl a) = (μ.val a).elim 0 x := rfl

omit [DecidableEq Roots] in
@[simp] theorem weights_data (μ : Rooting Roots V) (x : V → ℝ) (a : Data μ) :
    weights μ x (Sum.inr a) = x a.val := rfl

omit [DecidableEq Roots] in
theorem weights_unassigned (μ : Rooting Roots V) (x : V → ℝ) (a : Roots)
    (ha : μ.val a = none) : weights μ x (Sum.inl a) = 0 := by
  simp [weights, ha]

omit [DecidableEq Roots] in
theorem weights_assigned (μ : Rooting Roots V) (x : V → ℝ) (a : Roots) (v : V)
    (ha : μ.val a = some v) : weights μ x (Sum.inl a) = x v := by
  simp [weights, ha]

omit [DecidableEq Roots] in
@[simp] theorem weights_encode (μ : Rooting Roots V) (x : V → ℝ) (v : V) :
    weights μ x (encode μ v) = x v := by
  cases h : rootLabel μ v with
  | none =>
      let d : Data μ := ⟨v, (rootLabel_none_iff μ v).mp h⟩
      rw [show encode μ v = Sum.inr d from encode_data μ d]
      rfl
  | some a =>
      have ha := (rootLabel_some_iff μ v a).mp h
      rw [encode_root μ a v ha, weights_assigned μ x a v ha]

omit [DecidableEq Roots] in
theorem weights_outside_range (μ : Rooting Roots V) (x : V → ℝ)
    (w : Roots ⊕ Data μ) (hw : w ∉ Set.range (encode μ)) : weights μ x w = 0 := by
  cases w with
  | inl a =>
      cases ha : μ.val a with
      | none => exact weights_unassigned μ x a ha
      | some v => exact False.elim (hw ⟨v, encode_root μ a v ha⟩)
  | inr a => exact False.elim (hw ⟨a.val, encode_data μ a⟩)

omit [DecidableEq Roots] in
theorem weights_nonneg (μ : Rooting Roots V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (w : Roots ⊕ Data μ) : 0 ≤ weights μ x w := by
  cases w with
  | inl a => cases ha : μ.val a <;> simp [weights, ha, hx]
  | inr a => exact hx a.val

omit [DecidableEq Roots] in
theorem sum_weights [Fintype V] (μ : Rooting Roots V) (x : V → ℝ) :
    (∑ w, weights μ x w) = ∑ v, x v := by
  symm
  apply Fintype.sum_of_injective (encode μ) (encode_injective μ)
  · intro w hw
    exact weights_outside_range μ x w hw
  · intro v
    exact (weights_encode μ x v).symm

omit [DecidableEq Roots] in
theorem probability [Fintype V] (μ : Rooting Roots V) (x : V → ℝ)
    (hx : ProbabilityWeights x) : ProbabilityWeights (weights μ x) :=
  ⟨weights_nonneg μ x hx.1, (sum_weights μ x).trans hx.2⟩

/-- The presentation merely renames actual vertices and inserts isolated
root labels, so its polynomial is exactly the ordinary polynomial pulled
back along the classification map. -/
theorem edgePolynomial_graph {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V)
    (y : Roots ⊕ Data μ → ℝ) :
    (graph G μ).edgePolynomial y = G.edgePolynomial (y ∘ encode μ) := by
  unfold RGraph.edgePolynomial graph
  dsimp only
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.prod_image (fun a _ b _ hab => encode_injective μ hab)]
    rfl
  · intro a _ b _ hab
    exact Finset.image_injective (encode_injective μ) hab

/-- No normalization or inequality is used in the zero-extension score. -/
theorem edgePolynomial_weights {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V)
    (x : V → ℝ) : (graph G μ).edgePolynomial (weights μ x) = G.edgePolynomial x := by
  rw [edgePolynomial_graph]
  congr 1
  funext v
  exact weights_encode μ x v

theorem graph_pullback [Fintype V] {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V) :
    (graph G μ).pullback ⟨encode μ, encode_injective μ⟩ = G := by
  apply RGraph.ext
  ext e
  rw [RGraph.mem_pullback]
  simp only [Finset.map_eq_image, Function.Embedding.coeFn_mk, image_mem_graph_iff]
  exact ⟨fun h => h.2, fun h => ⟨G.uniform e h, h⟩⟩

/-- The zero-weight missing roots affect none of the finite weighted
homomorphism densities, including those with isolated source vertices. -/
theorem weightedHomDensity_weights [Fintype V] {U : Type*} [Fintype U] [DecidableEq U]
    {r : ℕ} (A : RGraph U r) (G : RGraph V r) (μ : Rooting Roots V) (x : V → ℝ) :
    A.weightedHomDensity (graph G μ) (weights μ x) = A.weightedHomDensity G x := by
  have h := A.weightedHomDensity_zero_extension (graph G μ)
    ⟨encode μ, encode_injective μ⟩ (weights μ x) (weights_outside_range μ x)
  simpa only [graph_pullback, Function.comp_def, Function.Embedding.coeFn_mk,
    weights_encode] using h.symm

/-- Unused isolated labels may be sent to any chosen ordinary vertex. -/
def decode (μ : Rooting Roots V) (v₀ : V) : Roots ⊕ Data μ → V
  | Sum.inl a => (μ.val a).getD v₀
  | Sum.inr a => a.val

omit [DecidableEq Roots] in
@[simp] theorem decode_encode (μ : Rooting Roots V) (v₀ v : V) :
    decode μ v₀ (encode μ v) = v := by
  cases h : rootLabel μ v with
  | none =>
      let d : Data μ := ⟨v, (rootLabel_none_iff μ v).mp h⟩
      rw [show encode μ v = Sum.inr d from encode_data μ d]
      rfl
  | some a =>
      have ha := (rootLabel_some_iff μ v a).mp h
      rw [encode_root μ a v ha]
      simp [decode, ha]

theorem decode_hom {r : ℕ} (G : RGraph V r) (μ : Rooting Roots V) (v₀ : V) :
    (graph G μ).IsHom G (decode μ v₀) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  simpa [Finset.image_image, Function.comp_def] using hd

theorem lagrangian_le_graph [Fintype V] {r : ℕ} (G : RGraph V r)
    (μ : Rooting Roots V) : G.lagrangian ≤ (graph G μ).lagrangian :=
  G.lagrangian_le_of_hom _ (encode μ) (graph_embedding G μ).isHom

theorem lagrangian_graph_of_nonempty [Fintype V] [Nonempty V] {r : ℕ}
    (G : RGraph V r) (μ : Rooting Roots V) : (graph G μ).lagrangian = G.lagrangian := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact le_antisymm ((graph G μ).lagrangian_le_of_hom G _ (decode_hom G μ v₀))
    (lagrangian_le_graph G μ)

/-- The positive-uniformity assumption covers the empty ordinary carrier,
where no probability weighting exists and both Lagrangians are zero. -/
theorem lagrangian_graph [Fintype V] {r : ℕ} (hr : 0 < r)
    (G : RGraph V r) (μ : Rooting Roots V) : (graph G μ).lagrangian = G.lagrangian := by
  cases isEmpty_or_nonempty V with
  | inr h => exact lagrangian_graph_of_nonempty G μ
  | inl h =>
      have hG : G.edges = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have hc := G.uniform e he
        have hz : e = ∅ := Finset.eq_empty_of_isEmpty e
        rw [hz, Finset.card_empty] at hc
        exact (Nat.ne_of_gt hr) hc.symm
      rw [G.lagrangian_of_isEmpty]
      apply RGraph.lagrangian_eq_zero_of_edges_empty
      simp [graph, hG]

end TuranUniversality.StructuralThree.PartialRootedWeights
