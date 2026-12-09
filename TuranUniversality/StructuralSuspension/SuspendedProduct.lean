module

public import TuranUniversality.StructuralSuspension.DataRestriction
public import TuranUniversality.StructuralSuspension.MassConvergence
public import TuranUniversality.StructuralSuspension.FixedRootFrameBound
public import TuranUniversality.Uniformity.Admissible
public import TuranUniversality.Density.EditPullback

@[expose] public section

/-! # Actual suspended products and propagation of data edits

An inner graph on the actual data subtype determines an outer graph on
the original carrier. Every root class is kept, and all choices of one
vertex from each root class accompany each inner edge. The symmetric
difference factors through the same construction. Thus the normalized
outer edit distance is the data edit distance times the actual suspension
mass factor, and is bounded by the proven universal suspension cap.
-/

open scoped BigOperators symmDiff
open Filter Topology

namespace TuranUniversality

namespace RGraph

theorem edgeSymmDifference_suspension {V : Type*} [DecidableEq V]
    (J K : RGraph V 3) (s : ℕ) :
    (J.suspension s).edgeSymmDifference (K.suspension s) =
      (J.edgeSymmDifference K).suspension s := by
  apply RGraph.ext
  exact (Finset.image_symmDiff J.edges K.edges (suspendEdge_injective s)).symm

end RGraph

namespace StructuralSuspension.Partition

open Density RGraph

universe u v
variable {V : Type u} [DecidableEq V] [Fintype V] {s : ℕ}

/-- Collapse root classes and retain a data vertex in its actual subtype. -/
def dataPlace (θ : V → Role s) (v : V) : Fin s ⊕ DataVertex θ :=
  match h : θ v with
  | .inl i => .inl i
  | .inr a => .inr ⟨v, (mem_dataSet θ v).mpr (by cases a; exact h)⟩

omit [DecidableEq V] in
@[simp] theorem dataPlace_eq_inl (θ : V → Role s) (v : V) (i : Fin s) :
    dataPlace θ v = .inl i ↔ θ v = .inl i := by
  unfold dataPlace
  split <;> rename_i a ha <;> simp [ha]

omit [DecidableEq V] in
@[simp] theorem dataPlace_eq_inr (θ : V → Role s) (v : V) (w : DataVertex θ) :
    dataPlace θ v = .inr w ↔ v = w.val := by
  have hw := (mem_dataSet θ w.val).mp w.property
  unfold dataPlace
  split
  · rename_i i h
    simp only [Sum.inl_ne_inr, false_iff]
    intro hv
    rw [← hv, h] at hw
    exact Sum.inl_ne_inr hw
  · simp only [Sum.inr.injEq, Subtype.ext_iff]

omit [DecidableEq V] in
theorem collapse_eq_map_dataPlace (θ : V → Role s) :
    collapse θ = fixedRootMap s Subtype.val ∘ dataPlace θ := by
  funext v
  change collapse θ v = fixedRootMap s Subtype.val (dataPlace θ v)
  unfold dataPlace
  split <;> rename_i a ha <;> simp [collapse, fixedRootMap, ha]

private theorem pushforward_dataPlace_sum (θ : V → Role s) (x : V → ℝ)
    (w : Fin s ⊕ DataVertex θ) :
    pushforwardWeight (dataPlace θ) x w =
      ∑ v, if dataPlace θ v = w then x v else 0 := by
  classical
  unfold pushforwardWeight
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v => dataPlace θ v = w))
    (by intro v; simp), Finset.sum_filter]

theorem pushforward_dataPlace (θ : V → Role s) (x : V → ℝ) :
    pushforwardWeight (dataPlace θ) x = Sum.elim (rootMass θ x) (fun v => x v.val) := by
  funext w
  rw [pushforward_dataPlace_sum]
  cases w with
  | inl i => simp only [dataPlace_eq_inl, Sum.elim_inl, rootMass_eq_sum]
  | inr v => simp only [dataPlace_eq_inr, Sum.elim_inr,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The full suspended product of an actual data graph and the root classes. -/
def suspendedProduct (θ : V → Role s) (J : RGraph (DataVertex θ) 3) : RGraph V (s + 3) :=
  (J.suspension s).inverseImage (dataPlace θ)

private theorem suspension_induced_mem_iff (J : RGraph V 3) (D : Finset V)
    (e : Finset (Fin s ⊕ D)) :
    e ∈ ((J.induced D).suspension s).edges ↔
      e.image (fixedRootMap s Subtype.val) ∈ (J.suspension s).edges := by
  constructor
  · exact fun he => fixedRootMap_isHom s (J.induced D) J Subtype.val
      (J.induced_isEmbedding D).2 e he
  · intro he
    obtain ⟨d, hd, hde⟩ := (J.mem_suspension s _).mp he
    have hdD : d ⊆ D := by
      intro v hv
      have hm : Sum.inr v ∈ e.image (fixedRootMap s Subtype.val) := by
        rw [← hde]
        exact (mem_suspendEdge_right s d v).mpr hv
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
      cases w with
      | inl i => simp [fixedRootMap] at hw
      | inr w =>
        have hval : w.val = v := Sum.inr.inj hw
        exact hval ▸ w.property
    obtain ⟨a, ha, had⟩ := J.exists_pullback_edge D hd hdD
    apply ((J.induced D).mem_suspension s e).mpr
    refine ⟨a, ha, ?_⟩
    apply Finset.image_injective (Function.injective_id.sumMap Subtype.val_injective)
    change (suspendEdge s a).image (fixedRootMap s Subtype.val) = _
    rw [suspendEdge_image_fixedRootMap, had, hde]
    rfl

/-- Restricting the projected graph to its actual data carrier leaves
the outer completion exactly unchanged. -/
theorem suspendedProduct_dataGraph_eq_completion
    (G : RGraph V (s + 3)) (θ : V → Role s) :
    suspendedProduct θ (dataGraph G θ) = completion G θ := by
  ext e
  simp only [suspendedProduct, completion, mem_inverseImage, dataGraph,
    suspension_induced_mem_iff, Finset.image_image, ← collapse_eq_map_dataPlace]

private theorem data_graphs_eq_of_empty (θ : V → Role s)
    (hD : ¬ (dataSet θ).Nonempty) (J K : RGraph (DataVertex θ) 3) : J = K := by
  have hempty (A : RGraph (DataVertex θ) 3) : A.edges = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [A.uniform e he]; decide : 0 < e.card)
    exact hD ⟨v.val, v.property⟩
  exact RGraph.ext ((hempty J).trans (hempty K).symm)

/-- Exact edit factor, with both sides zero when the data carrier is empty. -/
theorem suspendedProduct_edit_eq (θ : V → Role s) (J K : RGraph (DataVertex θ) 3) :
    (suspendedProduct θ J).normalizedEditDistance (suspendedProduct θ K) =
      MassConvergence.factor (rootMass θ (fun _ => (Fintype.card V : ℝ)⁻¹))
        (dataMass θ (fun _ => (Fintype.card V : ℝ)⁻¹)) *
          J.normalizedEditDistance K := by
  by_cases hD : (dataSet θ).Nonempty
  · have hDpos := Finset.card_pos.mpr hD
    have hn : 0 < Fintype.card V := hDpos.trans_le (Finset.card_le_univ _)
    have hnR : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hDR : ((dataSet θ).card : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [suspendedProduct, suspendedProduct, normalizedEditDistance_inverseImage,
      edgeSymmDifference_suspension, pushforward_dataPlace, suspension_polynomial,
      edgePolynomial_uniform, normalizedEditDistance, MassConvergence.factor,
      dataMass_uniform_eq]
    simp only [DataVertex, Fintype.card_coe]
    field_simp
  · have hJK := data_graphs_eq_of_empty θ hD J K
    subst K
    simp [normalizedEditDistance, edgeSymmDifference]

/-- Editing the data graph changes the actual outer product by at most
the universal suspension factor times the normalized inner edit. -/
theorem suspendedProduct_edit_le (θ : V → Role s) (J K : RGraph (DataVertex θ) 3) :
    (suspendedProduct θ J).normalizedEditDistance (suspendedProduct θ K) ≤
      MassConvergence.cap s * J.normalizedEditDistance K := by
  by_cases hD : (dataSet θ).Nonempty
  · let : Nonempty V := ⟨hD.choose⟩
    have hx : ProbabilityWeights (fun _ : V => (Fintype.card V : ℝ)⁻¹) :=
      probabilityWeights_uniform
    rw [suspendedProduct_edit_eq]
    exact mul_le_mul_of_nonneg_right
      (MassConvergence.factor_le_cap _ _ (rootMass_nonneg θ _ hx.1)
        (dataMass_nonneg θ _ hx.1) (dataMass_add_rootMass θ _ hx))
      (J.normalizedEditDistance_nonneg K)
  · have hJK := data_graphs_eq_of_empty θ hD J K
    subst K
    simp [normalizedEditDistance, edgeSymmDifference]

theorem suspendedProduct_edit_tendsto_zero
    {I : Type v} {W : I → Type u} [∀ i, DecidableEq (W i)] [∀ i, Fintype (W i)]
    (θ : ∀ i, W i → Role s) (J K : ∀ i, RGraph (DataVertex (θ i)) 3) (l : Filter I)
    (hedit : Tendsto (fun i => (J i).normalizedEditDistance (K i)) l (𝓝 0)) :
    Tendsto (fun i => (suspendedProduct (θ i) (J i)).normalizedEditDistance
      (suspendedProduct (θ i) (K i))) l (𝓝 0) := by
  apply squeeze_zero (fun i => (suspendedProduct (θ i) (J i)).normalizedEditDistance_nonneg _)
    (fun i => suspendedProduct_edit_le (θ i) (J i) (K i))
  simpa only [mul_zero] using hedit.const_mul (MassConvergence.cap s)

end StructuralSuspension.Partition
end TuranUniversality
