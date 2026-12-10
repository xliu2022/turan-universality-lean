module

public import TuranUniversality.Density.FiniteProfiles

@[expose] public section

/-! # Exact one-sided template bounds and pullback containment -/

namespace TuranUniversality.FiniteRolePattern

open Density

set_option backward.isDefEq.respectTransparency false

variable {R U V W : Type*} [DecidableEq R] [DecidableEq U]
  [DecidableEq V] [DecidableEq W]
  [Fintype U] [Fintype V] [Fintype W] [Fintype R] {r : ℕ}

omit [Fintype U] [Fintype R] in
theorem compatible_of_isHom (P : FiniteRolePattern R r) (H : RGraph U r)
    (ρ : V → R) (f : U → V) (hf : H.IsHom (P.graph ρ) f) :
    P.Compatible H (ρ ∘ f) := by
  intro e he
  have hm := ((P.mem_graph ρ (e.image f)).mp (hf e he)).2
  rwa [Finset.image_val_of_injOn (hf.injOn_edge he),Multiset.map_map] at hm

theorem weightedHomDensity_le_coordinate (P : FiniteRolePattern R r)
    (H : RGraph U r) (ρ : V → R) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    H.weightedHomDensity (P.graph ρ) x ≤ P.coordinate H (pushforwardWeight ρ x) := by
  rw [coordinate,← weightedMean_pushforward ρ x]
  apply weightedMean_mono x hx
  intro f
  by_cases hf : H.IsHom (P.graph ρ) f
  · simp [RGraph.homIndicator,truth,hf,P.compatible_of_isHom H ρ f hf]
  · rw [RGraph.homIndicator_of_not_hom _ _ hf]
    exact truth_nonneg _

omit [Fintype U] [DecidableEq U] [Fintype R] in
theorem inverseImage_subset_graph (P : FiniteRolePattern R r)
    (ρ : W → R) (f : V → W) :
    ((P.graph ρ).inverseImage f).edges ⊆ (P.graph (ρ ∘ f)).edges := by
  have h := P.compatible_of_isHom ((P.graph ρ).inverseImage f) ρ f
    ((P.graph ρ).inverseImage_projection f)
  intro e he
  exact (P.mem_graph _ _).mpr ⟨((P.graph ρ).inverseImage f).uniform e he,h e he⟩

end TuranUniversality.FiniteRolePattern
