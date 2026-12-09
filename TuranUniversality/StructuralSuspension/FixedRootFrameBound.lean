module

public import TuranUniversality.StructuralSuspension.FiniteWeightCoupling
public import TuranUniversality.Hypergraph.Clique

@[expose] public section

/-! # A fixed-root lower bound for suspended test graphs

Every homomorphism between actual three-graphs extends by fixing each
root label. These extensions inject into all homomorphisms between their
suspensions. Summing their nonnegative weights gives a lower bound for
every suspended test, and in particular for the suspended tetrahedron.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension

open Density RGraph

variable {U V : Type*}

/-- Extend a data map while fixing every root label. -/
def fixedRootMap (s : ℕ) (f : U → V) : Fin s ⊕ U → Fin s ⊕ V :=
  Sum.map id f

theorem fixedRootMap_injective (s : ℕ) :
    Function.Injective (fixedRootMap (U := U) (V := V) s) := by
  intro f g h
  funext u
  exact Sum.inr.inj (congrFun h (Sum.inr u))

theorem suspendEdge_image_fixedRootMap [DecidableEq U] [DecidableEq V]
    (s : ℕ) (e : Finset U) (f : U → V) :
    (suspendEdge s e).image (fixedRootMap s f) = suspendEdge s (e.image f) := by
  ext w
  cases w <;> simp [fixedRootMap, Finset.mem_image, Sum.exists]

theorem fixedRootMap_isHom [DecidableEq U] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (f : U → V) (hf : B.IsHom J f) :
    (B.suspension s).IsHom (J.suspension s) (fixedRootMap s f) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := (B.mem_suspension s e).mp he
  rw [suspendEdge_image_fixedRootMap]
  exact (J.mem_suspension s _).mpr ⟨d.image f, hf d hd, rfl⟩

/-- The fixed-root extension embeds the actual finite homomorphism sets. -/
def fixedRootHom [DecidableEq U] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3) :
    {f : U → V // B.IsHom J f} ↪
      {g : Fin s ⊕ U → Fin s ⊕ V // (B.suspension s).IsHom (J.suspension s) g} where
  toFun f := ⟨fixedRootMap s f.val, fixedRootMap_isHom s B J f.val f.property⟩
  inj' _f _g h := Subtype.ext (fixedRootMap_injective s (congrArg Subtype.val h))

theorem productWeight_fixedRootMap [Fintype U]
    (s : ℕ) (f : U → V) (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ) :
    productWeight (massWeights s y t a) (fixedRootMap s f) =
      (∏ i, y i) * t ^ Fintype.card U * productWeight a f := by
  simp only [productWeight, Fintype.prod_sum_type, fixedRootMap, massWeights,
    Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- Fixed root labels alone give this lower bound; no factor counting
other root permutations is needed. Normalization is not required. -/
theorem weightedHomDensity_suspension_fixedRoot_lower
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) (ha : ∀ v, 0 ≤ a v) :
    (∏ i, y i) * t ^ Fintype.card U * B.weightedHomDensity J a ≤
      (B.suspension s).weightedHomDensity (J.suspension s) (massWeights s y t a) := by
  classical
  have hw : ∀ v, 0 ≤ massWeights s y t a v := by
    intro v
    cases v with
    | inl i => exact hy i
    | inr v => exact mul_nonneg ht (ha v)
  rw [weightedHomDensity_eq_sum_homs, weightedHomDensity_eq_sum_homs]
  calc
    _ = ∑ f : {f : U → V // B.IsHom J f},
        productWeight (massWeights s y t a) (fixedRootMap s f.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      exact (productWeight_fixedRootMap s f.val y t a).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn (fixedRootHom s B J)
      · exact (fixedRootHom s B J).injective.injOn
      · exact Finset.subset_univ _
      · intro f _
        exact le_refl _
      · intro g _ _
        exact Finset.prod_nonneg (fun _ _ => hw _)

/-- In particular the suspended tetrahedron has positive mass whenever
the inner tetrahedron and every prescribed mass are positive. -/
theorem weightedHomDensity_tetrahedron_suspension_lower
    [Fintype V] [DecidableEq V]
    (s : ℕ) (J : RGraph V 3) (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : 0 ≤ t) (ha : ∀ v, 0 ≤ a v) :
    (∏ i, y i) * t ^ 4 * (clique (Fin 4) 3).weightedHomDensity J a ≤
      ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (massWeights s y t a) := by
  simpa only [Fintype.card_fin] using
    weightedHomDensity_suspension_fixedRoot_lower s (clique (Fin 4) 3) J y t a hy ht ha

theorem weightedHomDensity_tetrahedron_suspension_pos
    [Fintype V] [DecidableEq V]
    (s : ℕ) (J : RGraph V 3) (y : Fin s → ℝ) (t : ℝ) (a : V → ℝ)
    (hy : ∀ i, 0 < y i) (ht : 0 < t) (ha : ∀ v, 0 ≤ a v)
    (hframe : 0 < (clique (Fin 4) 3).weightedHomDensity J a) :
    0 < ((clique (Fin 4) 3).suspension s).weightedHomDensity
      (J.suspension s) (massWeights s y t a) := by
  have hprod : 0 < ∏ i, y i := Finset.prod_pos (fun i _ => hy i)
  exact (mul_pos (mul_pos hprod (pow_pos ht _)) hframe).trans_le
    (weightedHomDensity_tetrahedron_suspension_lower s J y t a
      (fun i => (hy i).le) ht.le ha)

/-- The fixed-root contribution at the existing balanced weighting has
an explicit positive coefficient depending only on the suspension size. -/
theorem weightedHomDensity_tetrahedron_balanced_lower
    [Fintype V] [DecidableEq V]
    (s : ℕ) (J : RGraph V 3) (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) :
    ((s + 3 : ℝ)⁻¹) ^ s * (3 / (s + 3 : ℝ)) ^ 4 *
      (clique (Fin 4) 3).weightedHomDensity J a ≤
      ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s a) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    massWeights, suspensionWeights] using
    weightedHomDensity_tetrahedron_suspension_lower s J
      (fun _ => (s + 3 : ℝ)⁻¹) (3 / (s + 3 : ℝ)) a
      (fun _ => by positivity) (by positivity) ha

theorem weightedHomDensity_tetrahedron_balanced_pos
    [Fintype V] [DecidableEq V]
    (s : ℕ) (J : RGraph V 3) (a : V → ℝ) (ha : ∀ v, 0 ≤ a v)
    (hframe : 0 < (clique (Fin 4) 3).weightedHomDensity J a) :
    0 < ((clique (Fin 4) 3).suspension s).weightedHomDensity
      (J.suspension s) (suspensionWeights s a) := by
  simpa only [massWeights, suspensionWeights] using
    weightedHomDensity_tetrahedron_suspension_pos s J
      (fun _ => (s + 3 : ℝ)⁻¹) (3 / (s + 3 : ℝ)) a
      (fun _ => by positivity) (by positivity) ha hframe

end TuranUniversality.StructuralSuspension
