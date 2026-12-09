module

public import TuranUniversality.RegistryStructuralStatement
public import TuranUniversality.Structural.WeightedBlowups
public import TuranUniversality.Hypergraph.PartitionCounts

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Fixed finite-profile stability on arbitrary finite carriers

The existing public stability statement is transported from finite ordinal
carriers to actual finite vertex types. Equivalences preserve the graph,
the exact role counts, and the normalized edge-edit distance. A finite
initial segment, including empty carriers, is filled with partitions of the
prescribed sizes. The limiting proportions follow from the original
floor-or-ceiling count condition.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality

universe u v

namespace RGraph

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {r : ℕ}

omit [Fintype W] in
theorem edgeSymmDifference_pullback (G H : RGraph W r) (e : V ↪ W) :
    (G.pullback e).edgeSymmDifference (H.pullback e) =
      (G.edgeSymmDifference H).pullback e := by
  apply RGraph.ext
  ext d
  simp only [edgeSymmDifference, Finset.mem_symmDiff, mem_pullback]
  tauto

theorem normalizedEditDistance_pullback_equiv (G H : RGraph W r) (e : V ≃ W) :
    (G.pullback e.toEmbedding).normalizedEditDistance (H.pullback e.toEmbedding) =
      G.normalizedEditDistance H := by
  rw [normalizedEditDistance_eq_polynomial, edgeSymmDifference_pullback,
    normalizedEditDistance_eq_polynomial]
  have hc := Fintype.card_congr e
  simpa only [hc, Function.comp_def] using
    (G.edgeSymmDifference H).pullback_equiv_polynomial e
      (fun _ => (Fintype.card W : ℝ)⁻¹)

end RGraph

namespace FiniteRolePattern

variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V] [Fintype W] {r k : ℕ}

theorem graph_pullback_equiv (P : FiniteRolePattern (Fin k) r)
    (ρ : W → Fin k) (e : V ≃ W) :
    (P.graph ρ).pullback e.toEmbedding = P.graph (ρ ∘ e) := by
  apply RGraph.ext
  ext d
  simp only [RGraph.mem_pullback, mem_graph, Finset.card_map, Finset.map_val,
    Multiset.map_map, Function.Embedding.coeFn_mk]
  tauto

end FiniteRolePattern

namespace PartitionRounding

theorem fiberSize_precomp_equiv {V : Type u} {W : Type v} {k : ℕ}
    [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    (e : V ≃ W) (ρ : W → Fin k) (a : Fin k) :
    fiberSize (ρ ∘ e) a = fiberSize ρ a := by
  simp only [fiberSize, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

end PartitionRounding

namespace StructuralSuspension

open PartitionRounding

variable {r k : ℕ}

/-- Relabel the actual carriers and apply the original ordinal-carrier
stability theorem, preserving the prescribed exact integer role counts. -/
theorem stableWithPattern_finite_carrier_of_pos
    (F : Finset (FiniteGraph r)) (P : FiniteRolePattern (Fin k) r)
    (d : ℕ → Fin k → ℕ) (hstable : Registry.Structural.StableWithPattern F P d)
    {V : ℕ → Type u} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) r) (hfree : ∀ i, familyFree F (G i))
    (hn : ∀ i, 0 < Fintype.card (V i))
    (hsize : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hlim : Tendsto (fun i => (RGraph.oneEdge r).homDensity (G i)) atTop
      (𝓝 (familyTuranDensity F))) :
    ∃ ρ : ∀ i, V i → Fin k,
      (∀ i a, fiberSize (ρ i) a = d (Fintype.card (V i)) a) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (P.graph (ρ i))) atTop (𝓝 0) := by
  classical
  let Q (i : ℕ) : RGraph (Fin (Fintype.card (V i))) r := (FiniteGraph.ofRGraph (G i)).2
  have hQfree : ∀ i, familyFree F (Q i) := fun i =>
    familyFree_of_embedding F _ (G i) (FiniteGraph.ofRGraph_embedding (G i)) (hfree i)
  have hQlim : Tendsto (fun i => (RGraph.oneEdge r).homDensity (Q i)) atTop
      (𝓝 (familyTuranDensity F)) := by
    apply hlim.congr'
    exact Eventually.of_forall fun i => ((RGraph.oneEdge r).homDensity_ofRGraph (G i)).symm
  obtain ⟨σ, hσ, hdist⟩ := hstable (fun i => Fintype.card (V i)) Q hn hsize hQfree hQlim
  let ρ (i : ℕ) : V i → Fin k := σ i ∘ Fintype.equivFin (V i)
  refine ⟨ρ, ?_, ?_⟩
  · intro i a
    exact (fiberSize_precomp_equiv (Fintype.equivFin (V i)) (σ i) a).trans (hσ i a)
  · apply hdist.congr'
    apply Eventually.of_forall
    intro i
    let e : Fin (Fintype.card (V i)) ≃ V i := (Fintype.equivFin (V i)).symm
    have hpat : (P.graph (ρ i)).pullback e.toEmbedding = P.graph (σ i) := by
      rw [FiniteRolePattern.graph_pullback_equiv]
      congr 1
      funext v
      simp [ρ, e]
    change (Q i).normalizedEditDistance (P.graph (σ i)) =
      (G i).normalizedEditDistance (P.graph (ρ i))
    rw [← hpat]
    exact RGraph.normalizedEditDistance_pullback_equiv (G i) (P.graph (ρ i)) e

/-- Every balanced floor-or-ceiling sequence has the prescribed limiting
proportions, even if its order is zero on a finite initial segment. -/
theorem balancedCounts_ratio_tendsto
    (z : Fin k → ℝ) (d : ℕ → Fin k → ℕ) (hz : ProbabilityWeights z)
    (hd : Registry.Structural.BalancedCounts z d)
    (n : ℕ → ℕ) (hsize : Tendsto n atTop atTop) (a : Fin k) :
    Tendsto (fun i => (d (n i) a : ℝ) / n i) atTop (𝓝 (z a)) := by
  have hsmall : Tendsto (fun i => (1 : ℝ) / n i) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  have herr : Tendsto (fun i => (d (n i) a : ℝ) / n i - z a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hsmall
    filter_upwards [hsize.eventually (eventually_ge_atTop 1)] with i hi
    have hn : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
    calc
      _ = |((d (n i) a : ℝ) - n i * z a) / n i| := by
        congr 1
        field_simp
      _ = |(d (n i) a : ℝ) - n i * z a| / n i := by
        rw [abs_div, abs_of_pos hn]
      _ ≤ _ := div_le_div_of_nonneg_right
        (floor_ceil_count_error (z a) (hz.1 a) (n i) _ ((hd (n i)).2 a)) hn.le
  simpa only [sub_add_cancel, zero_add] using herr.add_const (z a)

/-- The original fixed-profile stability statement now applies to every
actual finite carrier, with no nonempty-carrier assumption on early terms. -/
theorem stableWithPattern_finite_carrier
    (F : Finset (FiniteGraph r)) (P : FiniteRolePattern (Fin k) r)
    (z : Fin k → ℝ) (d : ℕ → Fin k → ℕ)
    (hstable : Registry.Structural.StableWithPattern F P d)
    (hz : ProbabilityWeights z) (hd : Registry.Structural.BalancedCounts z d)
    {V : ℕ → Type u} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) r) (hfree : ∀ i, familyFree F (G i))
    (hsize : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (hlim : Tendsto (fun i => (RGraph.oneEdge r).homDensity (G i)) atTop
      (𝓝 (familyTuranDensity F))) :
    ∃ ρ : ∀ i, V i → Fin k,
      (∀ i a, fiberSize (ρ i) a = d (Fintype.card (V i)) a) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (P.graph (ρ i))) atTop (𝓝 0) ∧
      ∀ a, Tendsto (fun i => (fiberSize (ρ i) a : ℝ) / Fintype.card (V i))
        atTop (𝓝 (z a)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsize.eventually (eventually_ge_atTop 1))
  have hmax : Tendsto (fun i : ℕ => max i N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun i hi => hi.trans (Nat.le_max_left _ _)⟩
  obtain ⟨σ, hσ, hdist⟩ := stableWithPattern_finite_carrier_of_pos F P d hstable
    (fun i => G (max i N)) (fun i => hfree (max i N))
    (fun i => lt_of_lt_of_le Nat.zero_lt_one (hN _ (Nat.le_max_right i N)))
    (hsize.comp hmax) (hlim.comp hmax)
  let error (i : ℕ) := (G (max i N)).normalizedEditDistance (P.graph (σ i))
  have hex (i : ℕ) : ∃ ρ : V i → Fin k,
      (∀ a, fiberSize ρ a = d (Fintype.card (V i)) a) ∧
      (N ≤ i → (G i).normalizedEditDistance (P.graph ρ) = error i) := by
    by_cases hi : N ≤ i
    · have hm : max i N = i := max_eq_left hi
      have hh : ∃ ρ : V (max i N) → Fin k,
          (∀ a, fiberSize ρ a = d (Fintype.card (V (max i N))) a) ∧
          (G (max i N)).normalizedEditDistance (P.graph ρ) = error i :=
        ⟨σ i, hσ i, rfl⟩
      have hh' : ∃ ρ : V i → Fin k,
          (∀ a, fiberSize ρ a = d (Fintype.card (V i)) a) ∧
          (G i).normalizedEditDistance (P.graph ρ) = error i := by
        have transfer (j : ℕ) (hj : max i N = j) :
            ∃ ρ : V j → Fin k,
              (∀ a, fiberSize ρ a = d (Fintype.card (V j)) a) ∧
              (G j).normalizedEditDistance (P.graph ρ) = error i := by
          cases hj
          exact hh
        exact transfer i hm
      obtain ⟨ρ, hρ, he⟩ := hh'
      exact ⟨ρ, hρ, fun _ => he⟩
    · obtain ⟨ρ, hρ⟩ := exists_fiberSize (V := V i) (d (Fintype.card (V i)))
        ((hd (Fintype.card (V i))).1)
      exact ⟨ρ, hρ, fun h => (hi h).elim⟩
  choose ρ hρ he using hex
  refine ⟨ρ, hρ, ?_, ?_⟩
  · apply hdist.congr'
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (he i hi).symm
  · intro a
    simpa only [hρ] using balancedCounts_ratio_tendsto z d hz hd
      (fun i => Fintype.card (V i)) hsize a

end StructuralSuspension
end TuranUniversality
