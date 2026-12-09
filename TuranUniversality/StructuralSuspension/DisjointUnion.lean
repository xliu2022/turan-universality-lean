module

public import TuranUniversality.Density.GeneralSampling
public import TuranUniversality.Density.WeightedHom
public import TuranUniversality.StructuralSuspension.ExactTransversal
public import TuranUniversality.Uniformity.Extensions

@[expose] public section

/-! # Actual disjoint unions for suspension recovery

We use the existing `RGraph.sumGraph`, on the complete sum of the two vertex
types. Its homomorphism set is the product of the two component homomorphism
sets, so arbitrary real weighted homomorphism densities multiply exactly.
-/

open scoped BigOperators

namespace TuranUniversality

universe u v w
variable {U : Type u} {V : Type v} {W : Type w}

namespace RGraph

variable [DecidableEq U] [DecidableEq V] [DecidableEq W] {r : ℕ}

/-- Restricting to the two summands is an equivalence of actual homomorphism sets. -/
def sumGraphHomEquiv (A : RGraph U r) (B : RGraph V r) (J : RGraph W r) :
    ({f : U → W // A.IsHom J f} × {f : V → W // B.IsHom J f}) ≃
      {f : U ⊕ V → W // (A.sumGraph B).IsHom J f} where
  toFun p := ⟨Sum.elim p.1.val p.2.val,
    (sumGraph_isHom_iff A B J _).mpr ⟨p.1.property, p.2.property⟩⟩
  invFun f := (⟨f.val ∘ Sum.inl, ((sumGraph_isHom_iff A B J _).mp f.property).1⟩,
    ⟨f.val ∘ Sum.inr, ((sumGraph_isHom_iff A B J _).mp f.property).2⟩)
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext v
    cases v <;> rfl

/-- Weighted homomorphism densities of an actual disjoint union multiply,
without positivity or probability normalization assumptions. -/
theorem sumGraph_weightedHomDensity [Fintype U] [Fintype V] [Fintype W]
    (A : RGraph U r) (B : RGraph V r) (J : RGraph W r) (x : W → ℝ) :
    (A.sumGraph B).weightedHomDensity J x =
      A.weightedHomDensity J x * B.weightedHomDensity J x := by
  classical
  rw [weightedHomDensity_eq_sum_homs, weightedHomDensity_eq_sum_homs,
    weightedHomDensity_eq_sum_homs]
  calc
    _ = ∑ p : {f : U → W // A.IsHom J f} × {f : V → W // B.IsHom J f},
        Density.productWeight x p.1.val * Density.productWeight x p.2.val := by
      symm
      apply Fintype.sum_equiv (sumGraphHomEquiv A B J)
      intro p
      change Density.productWeight x p.1.val * Density.productWeight x p.2.val =
        Density.productWeight x (Sum.elim p.1.val p.2.val)
      simp [Density.productWeight, Fintype.prod_sum_type]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

omit [DecidableEq W] in
theorem NoExactTransversal.sumGraph_left {A : RGraph U r}
    (hA : A.NoExactTransversal) (B : RGraph V r) : (A.sumGraph B).NoExactTransversal := by
  rintro ⟨T, hT⟩
  apply hA
  refine ⟨{v | Sum.inl v ∈ T}, ?_⟩
  intro e he
  obtain ⟨a, ha, huniq⟩ := hT (e.image Sum.inl)
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩))
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha.1
  refine ⟨v, ⟨hv, ha.2⟩, ?_⟩
  intro w hw
  exact Sum.inl.inj (huniq (Sum.inl w)
    ⟨Finset.mem_image.mpr ⟨w, hw.1, rfl⟩, hw.2⟩)

omit [DecidableEq W] in
theorem sumGraph_noIsolates (A : RGraph U r) (B : RGraph V r)
    (hA : Uniformity.NoIsolates A) (hB : Uniformity.NoIsolates B) :
    Uniformity.NoIsolates (A.sumGraph B) := by
  intro v
  cases v with
  | inl a =>
    obtain ⟨e, he, hae⟩ := hA a
    exact ⟨e.image Sum.inl,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩),
      Finset.mem_image.mpr ⟨a, hae, rfl⟩⟩
  | inr b =>
    obtain ⟨e, he, hbe⟩ := hB b
    exact ⟨e.image Sum.inr,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩),
      Finset.mem_image.mpr ⟨b, hbe, rfl⟩⟩

end RGraph

namespace StructuralSuspension

variable [DecidableEq U]

/-- Add an actual disjoint tetrahedron to a data test. -/
def recoveryData (A : RGraph U 3) : RGraph (Fin 4 ⊕ U) 3 :=
  (RGraph.clique (Fin 4) 3).sumGraph A

theorem recoveryData_noExactTransversal (A : RGraph U 3) :
    (recoveryData A).NoExactTransversal :=
  RGraph.clique_four_noExactTransversal.sumGraph_left A

theorem recoveryData_noIsolates (A : RGraph U 3) (hA : Uniformity.NoIsolates A) :
    Uniformity.NoIsolates (recoveryData A) :=
  RGraph.sumGraph_noIsolates _ A RGraph.clique_four_incident hA

theorem weightedHomDensity_recoveryData [Fintype U] [DecidableEq V] [Fintype V]
    (A : RGraph U 3) (J : RGraph V 3) (x : V → ℝ) :
    (recoveryData A).weightedHomDensity J x =
      (RGraph.clique (Fin 4) 3).weightedHomDensity J x * A.weightedHomDensity J x :=
  RGraph.sumGraph_weightedHomDensity _ A J x

end StructuralSuspension
end TuranUniversality
