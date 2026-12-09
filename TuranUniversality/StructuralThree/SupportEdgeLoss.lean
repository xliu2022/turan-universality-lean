module

public import TuranUniversality.StructuralThree.EdgeLoss

@[expose] public section

/-! # Missing edges on the positive and heavy supports

These conclusions permit zero-weight vertices. Vanishing loss forces every
allowed edge on the positive support to be present. A positive weight cutoff
also turns weighted loss into an actual missing-edge count.
-/

namespace TuranUniversality.RGraph

open scoped BigOperators

universe u

variable {V : Type u} [DecidableEq V] {r : ℕ}

theorem missing_product_le_loss (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (e : Finset V) (he : e ∈ G.edges) (hn : e ∉ H.edges) :
    (∏ v ∈ e, x v) ≤ G.missingEdgeWeight H x := by
  rw [missingEdgeWeight_eq_sum]
  exact Finset.single_le_sum (f := fun f : Finset V => ∏ v ∈ f, x v)
    (fun f _ => Finset.prod_nonneg fun v _ => hx v)
    (Finset.mem_sdiff.mpr ⟨he, hn⟩)

theorem edge_mem_of_positive_of_zero_loss (G H : RGraph V r) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hloss : G.missingEdgeWeight H x = 0)
    (e : Finset V) (he : e ∈ G.edges) (hpos : ∀ v ∈ e, 0 < x v) : e ∈ H.edges := by
  by_contra hn
  have hle := G.missing_product_le_loss H x hx e he hn
  have hp := Finset.prod_pos hpos
  rw [hloss] at hle
  linarith

theorem edges_agree_on_positive_support (G H : RGraph V r) (hsub : H.edges ⊆ G.edges)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hloss : G.missingEdgeWeight H x = 0)
    (e : Finset V) (hpos : ∀ v ∈ e, 0 < x v) :
    e ∈ G.edges ↔ e ∈ H.edges :=
  ⟨fun he => G.edge_mem_of_positive_of_zero_loss H x hx hloss e he hpos, fun he => hsub he⟩

noncomputable def heavyMissingEdges (G H : RGraph V r) (x : V → ℝ) (τ : ℝ) :
    Finset (Finset V) := by
  classical
  exact (G.edges \ H.edges).filter fun e => ∀ v ∈ e, τ ≤ x v

theorem heavyMissingEdges_subset (G H : RGraph V r) (x : V → ℝ) (τ : ℝ) :
    G.heavyMissingEdges H x τ ⊆ G.edges \ H.edges := by
  classical
  exact Finset.filter_subset _ _

theorem heavy_missing_count_bound (G H : RGraph V r) (x : V → ℝ) (τ : ℝ)
    (hx : ∀ v, 0 ≤ x v) (hτ : 0 ≤ τ) :
    ((G.heavyMissingEdges H x τ).card : ℝ) * τ ^ r ≤ G.missingEdgeWeight H x := by
  classical
  have hprod (e : Finset V) (he : e ∈ G.heavyMissingEdges H x τ) :
      τ ^ r ≤ ∏ v ∈ e, x v := by
    have hmem := Finset.mem_filter.mp he
    have hc := G.uniform e (Finset.mem_sdiff.mp hmem.1).1
    calc
      τ ^ r = ∏ _v ∈ e, τ := by simp [hc]
      _ ≤ ∏ v ∈ e, x v := Finset.prod_le_prod₀ (fun _ _ => hτ) hmem.2
  calc
    _ = ∑ _e ∈ G.heavyMissingEdges H x τ, τ ^ r := by simp
    _ ≤ ∑ e ∈ G.heavyMissingEdges H x τ, ∏ v ∈ e, x v :=
      Finset.sum_le_sum hprod
    _ ≤ G.missingEdgeWeight H x :=
      Finset.sum_le_sum_of_subset_of_nonneg (G.heavyMissingEdges_subset H x τ)
        (fun e _ _ => Finset.prod_nonneg fun v _ => hx v)

end TuranUniversality.RGraph
