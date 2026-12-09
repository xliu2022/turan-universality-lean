module

public import TuranUniversality.StructuralSuspension.FrameRigidity
public import TuranUniversality.StructuralSuspension.FixedRootFrameBound
public import TuranUniversality.StructuralSuspension.DisjointUnion
public import TuranUniversality.Uniformity.Extensions
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! # Exact weighted recovery for rigid suspended tests

The actual homomorphism set of a rigid suspension is in bijection with a
root permutation and a homomorphism of the data graphs. Summing the weights
over this equivalence gives the complete factorial coefficient, for arbitrary
real weights before any probability or positivity assumptions.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension

open Density RGraph

universe u v
variable {U : Type u} {V : Type v}

theorem suspendEdge_image_sumMap [DecidableEq U] [DecidableEq V]
    (s : ℕ) (e : Finset U) (σ : Equiv.Perm (Fin s)) (f : U → V) :
    (suspendEdge s e).image (Sum.map σ f) = suspendEdge s (e.image f) := by
  ext a
  cases a with
  | inl i => simpa [Finset.mem_image, Sum.exists] using σ.surjective i
  | inr v => simp [Finset.mem_image, Sum.exists]

/-- Any root permutation and any actual data homomorphism extend together. -/
theorem suspension_sumMap_isHom [DecidableEq U] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (σ : Equiv.Perm (Fin s)) (f : U → V) (hf : B.IsHom J f) :
    (B.suspension s).IsHom (J.suspension s) (Sum.map σ f) := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := (B.mem_suspension s e).mp he
  rw [suspendEdge_image_sumMap]
  exact (J.mem_suspension s _).mpr ⟨d.image f, hf d hd, rfl⟩

/-- Full factorization of the actual homomorphism set, with no quotient by
root permutations. The no-isolates hypothesis concerns the source only. -/
noncomputable def suspensionHomEquiv [DecidableEq U] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (hB : B.NoExactTransversal) (hno : Uniformity.NoIsolates B) :
    (Equiv.Perm (Fin s) × {f : U → V // B.IsHom J f}) ≃
      {f : Fin s ⊕ U → Fin s ⊕ V // (B.suspension s).IsHom (J.suspension s) f} := by
  let build := fun p : Equiv.Perm (Fin s) × {f : U → V // B.IsHom J f} =>
    (⟨Sum.map p.1 p.2.val, suspension_sumMap_isHom s B J p.1 p.2.val p.2.property⟩ :
      {f : Fin s ⊕ U → Fin s ⊕ V // (B.suspension s).IsHom (J.suspension s) f})
  apply Equiv.ofBijective build
  constructor
  · intro p q hpq
    have h := congrArg Subtype.val hpq
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact Sum.inl.inj (congrFun h (Sum.inl i))
    · apply Subtype.ext
      funext v
      exact Sum.inr.inj (congrFun h (Sum.inr v))
  · rintro ⟨f, hf⟩
    obtain ⟨σ, g, hfg, hg⟩ := suspension_hom_factorization hB hno hf
    exact ⟨(σ, ⟨g, hg⟩), Subtype.ext hfg.symm⟩

@[simp] theorem suspensionHomEquiv_apply [DecidableEq U] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (hB : B.NoExactTransversal) (hno : Uniformity.NoIsolates B)
    (p : Equiv.Perm (Fin s) × {f : U → V // B.IsHom J f}) :
    (suspensionHomEquiv s B J hB hno p).val = Sum.map p.1 p.2.val := rfl

theorem productWeight_sumMap [Fintype U]
    (s : ℕ) (σ : Equiv.Perm (Fin s)) (f : U → V)
    (y : Fin s → ℝ) (t : ℝ) (x : V → ℝ) :
    productWeight (massWeights s y t x) (Sum.map σ f) =
      (∏ i, y i) * t ^ Fintype.card U * productWeight x f := by
  simp only [productWeight, Fintype.prod_sum_type, massWeights, Sum.map_inl,
    Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Equiv.prod_comp]
  ring

/-- Exact weighted factorization for a suspended test with rigid roots.
No normalization, positivity, or nonemptiness of the target is required. -/
theorem weightedHomDensity_suspension_massWeights
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (hB : B.NoExactTransversal) (hno : Uniformity.NoIsolates B)
    (y : Fin s → ℝ) (t : ℝ) (x : V → ℝ) :
    (B.suspension s).weightedHomDensity (J.suspension s) (massWeights s y t x) =
      (s.factorial : ℝ) * (∏ i, y i) * t ^ Fintype.card U * B.weightedHomDensity J x := by
  classical
  calc
    _ = ∑ p : Equiv.Perm (Fin s) × {f : U → V // B.IsHom J f},
        productWeight (massWeights s y t x) (Sum.map p.1 p.2.val) := by
      rw [weightedHomDensity_eq_sum_homs]
      exact (Fintype.sum_equiv (suspensionHomEquiv s B J hB hno) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simp_rw [productWeight_sumMap]
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← weightedHomDensity_eq_sum_homs,
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- The complete balanced suspension coefficient, including all `s!`
permutations of the roots. It holds for arbitrary real data weights. -/
theorem weightedHomDensity_suspension_balanced
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (B : RGraph U 3) (J : RGraph V 3)
    (hB : B.NoExactTransversal) (hno : Uniformity.NoIsolates B) (x : V → ℝ) :
    (B.suspension s).weightedHomDensity (J.suspension s) (suspensionWeights s x) =
      (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
        (3 / (s + 3 : ℝ)) ^ Fintype.card U * B.weightedHomDensity J x := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    massWeights, suspensionWeights] using
    weightedHomDensity_suspension_massWeights s B J hB hno
      (fun _ => (s + 3 : ℝ)⁻¹) (3 / (s + 3 : ℝ)) x

/-- The exact balanced frame density, with all root permutations counted. -/
theorem weightedHomDensity_tetrahedron_balanced
    [Fintype V] [DecidableEq V] (s : ℕ) (J : RGraph V 3) (x : V → ℝ) :
    ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s x) =
      (s.factorial : ℝ) * ((s + 3 : ℝ)⁻¹) ^ s *
        (3 / (s + 3 : ℝ)) ^ 4 * (clique (Fin 4) 3).weightedHomDensity J x := by
  simpa only [Fintype.card_fin] using
    weightedHomDensity_suspension_balanced s (clique (Fin 4) 3) J
      clique_four_noExactTransversal clique_four_incident x

theorem weightedHomDensity_tetrahedron_balanced_pos_iff
    [Fintype V] [DecidableEq V] (s : ℕ) (J : RGraph V 3) (x : V → ℝ) :
    0 < ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s x) ↔
      0 < (clique (Fin 4) 3).weightedHomDensity J x := by
  rw [weightedHomDensity_tetrahedron_balanced]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- The suspended disjoint union of a tetrahedron and `A` separates into
the actual suspended-frame density and the original `A` coordinate. -/
theorem weightedHomDensity_recovery_suspension
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (A : RGraph U 3) (J : RGraph V 3)
    (hA : Uniformity.NoIsolates A) (x : V → ℝ) :
    ((recoveryData A).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s x) =
      (3 / (s + 3 : ℝ)) ^ Fintype.card U *
        ((clique (Fin 4) 3).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s x) * A.weightedHomDensity J x := by
  rw [weightedHomDensity_suspension_balanced s (recoveryData A) J
      (recoveryData_noExactTransversal A) (recoveryData_noIsolates A hA),
    weightedHomDensity_recoveryData, weightedHomDensity_tetrahedron_balanced]
  simp only [Fintype.card_sum, Fintype.card_fin, pow_add]
  ring

/-- Divide by a nonzero actual frame coordinate to recover the scaled
data coordinate. The identity allows arbitrary real weights. -/
theorem weightedHomDensity_recovery_quotient
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (A : RGraph U 3) (J : RGraph V 3)
    (hA : Uniformity.NoIsolates A) (x : V → ℝ)
    (hframe : ((clique (Fin 4) 3).suspension s).weightedHomDensity
      (J.suspension s) (suspensionWeights s x) ≠ 0) :
    ((recoveryData A).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s x) /
      ((clique (Fin 4) 3).suspension s).weightedHomDensity
        (J.suspension s) (suspensionWeights s x) =
      (3 / (s + 3 : ℝ)) ^ Fintype.card U * A.weightedHomDensity J x := by
  rw [weightedHomDensity_recovery_suspension s A J hA x]
  field_simp

/-- Explicit recovery from two actual balanced-suspension coordinates. -/
theorem weightedHomDensity_recovery_ratio_of_frame_ne_zero
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (A : RGraph U 3) (J : RGraph V 3)
    (hA : Uniformity.NoIsolates A) (x : V → ℝ)
    (hframe : ((clique (Fin 4) 3).suspension s).weightedHomDensity
      (J.suspension s) (suspensionWeights s x) ≠ 0) :
    A.weightedHomDensity J x = ((s + 3 : ℝ) / 3) ^ Fintype.card U *
      (((recoveryData A).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s x) /
        ((clique (Fin 4) 3).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s x)) := by
  rw [weightedHomDensity_recovery_quotient s A J hA x hframe]
  have hscale : ((s + 3 : ℝ) / 3) ^ Fintype.card U *
      (3 / (s + 3 : ℝ)) ^ Fintype.card U = 1 := by
    rw [← mul_pow]
    have hbase : ((s + 3 : ℝ) / 3) * (3 / (s + 3 : ℝ)) = 1 := by
      field_simp
    rw [hbase, one_pow]
  rw [← mul_assoc, hscale, one_mul]

/-- Positive inner frame density supplies the nonzero denominator in the
explicit recovery formula. No sign assumption on the other weights is needed. -/
theorem weightedHomDensity_recovery_ratio
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (s : ℕ) (A : RGraph U 3) (J : RGraph V 3)
    (hA : Uniformity.NoIsolates A) (x : V → ℝ)
    (hframe : 0 < (clique (Fin 4) 3).weightedHomDensity J x) :
    A.weightedHomDensity J x = ((s + 3 : ℝ) / 3) ^ Fintype.card U *
      (((recoveryData A).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s x) /
        ((clique (Fin 4) 3).suspension s).weightedHomDensity
          (J.suspension s) (suspensionWeights s x)) :=
  weightedHomDensity_recovery_ratio_of_frame_ne_zero s A J hA x
    (((weightedHomDensity_tetrahedron_balanced_pos_iff s J x).mpr hframe).ne')

end TuranUniversality.StructuralSuspension
