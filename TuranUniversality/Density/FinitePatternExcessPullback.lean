module

public import TuranUniversality.Density.FinitePatternPullback
public import TuranUniversality.Density.EditPullback

@[expose] public section

/-! # Extra edges pull back to the full original-role template

The full template may contain more edges than its simple quotient pullback.
This only decreases the extra-edge subgraph, so it needs no collision error.
-/

namespace TuranUniversality.FiniteRolePattern

open Density
open Filter

variable {R V W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {r : ℕ}

theorem inverseImage_excess_subset (P : FiniteRolePattern R r)
    (G : RGraph W r) (ρ : W → R) (f : V → W) :
    ((G.inverseImage f).edgeDifference (P.graph (ρ ∘ f))).edges ⊆
      ((G.edgeDifference (P.graph ρ)).inverseImage f).edges := by
  intro e he
  obtain ⟨hG,hT⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hecard,heG⟩ := (RGraph.mem_inverseImage G f e).mp hG
  apply (RGraph.mem_inverseImage _ _ _).mpr
  refine ⟨hecard,Finset.mem_sdiff.mpr ⟨heG,?_⟩⟩
  intro heT
  exact hT (P.inverseImage_subset_graph ρ f
    ((RGraph.mem_inverseImage _ _ _).mpr ⟨hecard,heT⟩))

theorem inverseImage_excess_polynomial_le (P : FiniteRolePattern R r)
    (G : RGraph W r) (ρ : W → R) (f : V → W) (x : V → ℝ) (hx : ∀ v,0 ≤ x v) :
    ((G.inverseImage f).edgeDifference (P.graph (ρ ∘ f))).edgePolynomial x ≤
      (G.edgeDifference (P.graph ρ)).edgePolynomial (pushforwardWeight f x) := by
  calc
    _ ≤ ((G.edgeDifference (P.graph ρ)).inverseImage f).edgePolynomial x :=
      RGraph.edgePolynomial_mono _ _ (P.inverseImage_excess_subset G ρ f) hx
    _ = _ := RGraph.edgePolynomial_inverseImage _ _ _

theorem inverseImage_excess_tendsto_zero {ι : Type*} {l : Filter ι}
    {V W : ι → Type*} [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
    [∀ i,DecidableEq (W i)] [∀ i,Fintype (W i)]
    (P : FiniteRolePattern R r) (G : ∀ i,RGraph (W i) r)
    (ρ : ∀ i,W i → R) (f : ∀ i,V i → W i) (x : ∀ i,V i → ℝ)
    (hx : ∀ i v,0 ≤ x i v)
    (hs : Tendsto (fun i => ((G i).edgeDifference (P.graph (ρ i))).edgePolynomial
      (pushforwardWeight (f i) (x i))) l (nhds 0)) :
    Tendsto (fun i => (((G i).inverseImage (f i)).edgeDifference
      (P.graph (ρ i ∘ f i))).edgePolynomial (x i)) l (nhds 0) :=
  squeeze_zero (fun i => RGraph.edgePolynomial_nonneg _ (hx i))
    (fun i => P.inverseImage_excess_polynomial_le (G i) (ρ i) (f i) (x i) (hx i)) hs

end TuranUniversality.FiniteRolePattern
