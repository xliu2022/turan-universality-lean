module

public import TuranUniversality.StructuralSuspension.PartitionWeights
public import TuranUniversality.Hypergraph.InducedMaps
public import TuranUniversality.Density.WeightedHomZeroExtension
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # The actual uniformly weighted data graph

For uniform ambient weights, normalized data weights are exactly uniform
weights on the data vertices, extended by zero at every root vertex. The
actual induced data graph therefore has the same inner polynomial and all
the same weighted homomorphism coordinates. These identities include an
empty data set and tests with isolated vertices or no vertices.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension.Partition

universe u v w
variable {V : Type u} {U : Type v} [DecidableEq V] [Fintype V]
  [DecidableEq U] [Fintype U] {s : ℕ}

/-- The vertices assigned the actual data role by the specified partition. -/
def dataSet (θ : V → Role s) : Finset V :=
  Finset.univ.filter (fun v => θ v = .inr ())

abbrev DataVertex (θ : V → Role s) := ↥(dataSet θ)

omit [DecidableEq V] in
@[simp] theorem mem_dataSet (θ : V → Role s) (v : V) :
    v ∈ dataSet θ ↔ θ v = .inr () := by simp [dataSet]

/-- The actual projected triples, on precisely their assigned data carrier. -/
noncomputable def dataGraph (G : RGraph V (s + 3)) (θ : V → Role s) :
    RGraph (DataVertex θ) 3 :=
  (projected G θ).induced (dataSet θ)

theorem dataGraph_isEmbedding (G : RGraph V (s + 3)) (θ : V → Role s) :
    (dataGraph G θ).IsEmbedding (projected G θ) Subtype.val :=
  (projected G θ).induced_isEmbedding (dataSet θ)

theorem Presents.dataGraph_free {F : Finset (FiniteGraph 3)}
    {G : RGraph V (s + 3)} {θ : V → Role s} (h : Presents F G θ) :
    familyHomFree F (dataGraph G θ) :=
  familyHomFree_of_hom F _ _ (dataGraph_isEmbedding G θ).2 h.free

theorem rootMass_uniform_eq (θ : V → Role s) (i : Fin s) :
    rootMass θ (fun _ => (Fintype.card V : ℝ)⁻¹) i =
      ((Finset.univ.filter (fun v => θ v = .inl i)).card : ℝ) / Fintype.card V := by
  rw [rootMass_eq_sum, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem dataMass_uniform_eq (θ : V → Role s) :
    dataMass θ (fun _ => (Fintype.card V : ℝ)⁻¹) =
      ((dataSet θ).card : ℝ) / Fintype.card V := by
  rw [dataMass_eq_sum, ← Finset.sum_filter]
  simp only [dataSet, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem dataMass_uniform_mul_card (θ : V → Role s) :
    dataMass θ (fun _ => (Fintype.card V : ℝ)⁻¹) * Fintype.card V =
      ((dataSet θ).card : ℝ) := by
  rw [dataMass_uniform_eq]
  by_cases hn : Fintype.card V = 0
  · have hd : (dataSet θ).card = 0 :=
      Nat.eq_zero_of_le_zero (by simpa only [hn] using Finset.card_le_univ (dataSet θ))
    simp only [hn, hd, Nat.cast_zero, div_zero, mul_zero]
  · exact div_mul_cancel₀ _ (by exact_mod_cast hn)

theorem dataMass_uniform_pos_iff (θ : V → Role s) :
    0 < dataMass θ (fun _ => (Fintype.card V : ℝ)⁻¹) ↔ (dataSet θ).Nonempty := by
  rw [dataMass_uniform_eq]
  constructor
  · intro h
    by_contra hn
    have hd := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [hd, Finset.card_empty, Nat.cast_zero, zero_div, lt_self_iff_false] at h
  · intro h
    have hn : 0 < Fintype.card V :=
      (Finset.card_pos.mpr h).trans_le (Finset.card_le_univ _)
    exact div_pos (by exact_mod_cast Finset.card_pos.mpr h) (by exact_mod_cast hn)

/-- For every vertex, including roots of weight zero, the normalized
weight is the uniform data weight extended by zero. -/
theorem normalizedDataWeight_uniform_eq (θ : V → Role s) (v : V) :
    normalizedDataWeight θ (fun _ => (Fintype.card V : ℝ)⁻¹) v =
      if θ v = .inr () then (((dataSet θ).card : ℝ)⁻¹) else 0 := by
  by_cases hv : θ v = .inr ()
  · have hD : 0 < (dataSet θ).card :=
      Finset.card_pos.mpr ⟨v, (mem_dataSet θ v).mpr hv⟩
    have hn : 0 < Fintype.card V := hD.trans_le (Finset.card_le_univ _)
    have hnR : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hDR : ((dataSet θ).card : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [normalizedDataWeight, dataWeight_eq, dataMass_uniform_eq, hv, ite_true]
    field_simp [hnR, hDR]
  · simp only [normalizedDataWeight, dataWeight_eq, hv, ite_false, zero_div]

theorem normalizedDataWeight_uniform_on_data (θ : V → Role s) (v : DataVertex θ) :
    normalizedDataWeight θ (fun _ => (Fintype.card V : ℝ)⁻¹) v.val =
      (Fintype.card (DataVertex θ) : ℝ)⁻¹ := by
  rw [normalizedDataWeight_uniform_eq, ite_eq_left ((mem_dataSet θ v.val).mp v.property)]
  simp only [DataVertex, Fintype.card_coe]

theorem normalizedDataWeight_eq_zero_of_not_mem_dataSet
    (θ : V → Role s) (x : V → ℝ) {v : V} (hv : v ∉ dataSet θ) :
    normalizedDataWeight θ x v = 0 := by
  have hθ : θ v ≠ .inr () := by simpa only [mem_dataSet] using hv
  simp only [normalizedDataWeight, dataWeight_eq, hθ, ite_false, zero_div]

theorem dataGraph_polynomial_normalized
    (G : RGraph V (s + 3)) (θ : V → Role s) (x : V → ℝ) :
    (dataGraph G θ).edgePolynomial (fun v => normalizedDataWeight θ x v.val) =
      (projected G θ).edgePolynomial (normalizedDataWeight θ x) := by
  apply (projected G θ).edgePolynomial_pullback
    (Function.Embedding.subtype (fun v => v ∈ dataSet θ)) (normalizedDataWeight θ x)
  intro v hv
  apply normalizedDataWeight_eq_zero_of_not_mem_dataSet θ x
  simpa only [Function.Embedding.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq]
    using hv

theorem dataGraph_weightedHomDensity_normalized
    (G : RGraph V (s + 3)) (θ : V → Role s) (A : RGraph U 3) (x : V → ℝ) :
    A.weightedHomDensity (dataGraph G θ) (fun v => normalizedDataWeight θ x v.val) =
      A.weightedHomDensity (projected G θ) (normalizedDataWeight θ x) := by
  apply A.weightedHomDensity_zero_extension (projected G θ)
    (Function.Embedding.subtype (fun v => v ∈ dataSet θ)) (normalizedDataWeight θ x)
  intro v hv
  apply normalizedDataWeight_eq_zero_of_not_mem_dataSet θ x
  simpa only [Function.Embedding.coe_subtype, Subtype.range_coe_subtype, Set.mem_ofPred_eq]
    using hv

/-- Ordinary edge count on the actual data carrier, valid also at zero
data order under the usual zero-division convention. -/
theorem dataGraph_polynomial_uniform
    (G : RGraph V (s + 3)) (θ : V → Role s) :
    (projected G θ).edgePolynomial
        (normalizedDataWeight θ (fun _ => (Fintype.card V : ℝ)⁻¹)) =
      ((dataGraph G θ).edges.card : ℝ) / ((dataSet θ).card : ℝ) ^ 3 := by
  rw [← dataGraph_polynomial_normalized]
  simp_rw [normalizedDataWeight_uniform_on_data]
  rw [RGraph.edgePolynomial_uniform]
  simp only [DataVertex, Fintype.card_coe, inv_pow, div_eq_mul_inv]

/-- All ordinary inner homomorphism coordinates equal the weighted
coordinates on the original carrier, including empty-data cases. -/
theorem normalizedDataWeight_weightedHom_eq_dataGraph
    (G : RGraph V (s + 3)) (θ : V → Role s) (A : RGraph U 3) :
    A.weightedHomDensity (projected G θ)
        (normalizedDataWeight θ (fun _ => (Fintype.card V : ℝ)⁻¹)) =
      A.homDensity (dataGraph G θ) := by
  rw [← dataGraph_weightedHomDensity_normalized]
  simp_rw [normalizedDataWeight_uniform_on_data]
  exact A.weightedHomDensity_uniform (dataGraph G θ)

/-- A positive limiting data proportion and growing ambient orders force
the actual data orders to grow. -/
theorem dataSet_size_tendsto
    {I : Type w} {W : I → Type u} [∀ i, DecidableEq (W i)] [∀ i, Fintype (W i)]
    (θ : ∀ i, W i → Role s) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (W i)) l atTop)
    {c : ℝ} (hc : 0 < c)
    (hmass : Tendsto (fun i => dataMass (θ i)
      (fun _ => (Fintype.card (W i) : ℝ)⁻¹)) l (𝓝 c)) :
    Tendsto (fun i => (dataSet (θ i)).card) l atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  simpa only [Function.comp_apply, dataMass_uniform_mul_card] using
    Filter.Tendsto.pos_mul_atTop hc hmass (tendsto_natCast_atTop_atTop.comp hsize)

end TuranUniversality.StructuralSuspension.Partition
