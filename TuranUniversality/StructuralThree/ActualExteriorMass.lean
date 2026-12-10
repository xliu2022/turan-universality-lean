module

public import TuranUniversality.StructuralThree.ActualCoreComparison
public import TuranUniversality.StructuralThree.PhysicalSubcoreExterior

/-!
# The completed reservoirs are actual exterior type masses

An injective retained core partitions each original declared type into
its retained vertices and its exterior vertices.  Thus the reservoir
coordinates of the comparison vector are literal sums of unchanged
exterior weights.  Reindexing the core leaves that exterior unchanged.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.PhysicalSubcoreExterior

open scoped BigOperators
open Weighted

universe u v w z
variable {Core : Type u} {Other : Type v} {Data : Type w} {Kinds : Type z}
  [Fintype Core] [DecidableEq Core] [Fintype Other] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]

omit [DecidableEq Core] [Fintype Data] [Fintype Kinds] [DecidableEq Kinds] in
theorem image_comp_equiv (f : Core → Data) (e : Other ≃ Core) :
    Finset.univ.image (f ∘ e) = Finset.univ.image f := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, congrArg f (e.apply_symm_apply i)⟩

omit [DecidableEq Core] [Fintype Data] [Fintype Kinds] [DecidableEq Kinds] in
theorem outsideWeight_image_comp_equiv (f : Core → Data) (e : Other ≃ Core) (x : Data → ℝ) :
    outsideWeight (Finset.univ.image (f ∘ e)) x = outsideWeight (Finset.univ.image f) x := by
  rw [image_comp_equiv]

omit [Fintype Other] in
theorem core_block_image (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (hk : ∀ i, kind (f i) = coreKind i) (A : Kinds) :
    ((typePartition coreKind).block A).image f =
      ((typePartition kind).block A).filter (fun a => a ∈ Finset.univ.image f) := by
  ext a
  constructor
  · rintro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact (mem_typePartition kind A (f i)).mpr
      ((hk i).trans ((mem_typePartition coreKind A i).mp hi))
  · intro ha
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    exact (mem_typePartition coreKind A i).mpr
      ((hk i).symm.trans ((mem_typePartition kind A (f i)).mp ha))

omit [Fintype Other] in
/-- This is an identity for the original coordinates, without any
nonnegativity or normalization requirement. -/
theorem type_mass_eq (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (hf : Function.Injective f) (hk : ∀ i, kind (f i) = coreKind i)
    (x : Data → ℝ) (A : Kinds) :
    (typePartition kind).mass (outsideWeight (Finset.univ.image f) x) A =
      (typePartition kind).mass x A - (typePartition coreKind).mass (x ∘ f) A := by
  have hc : (typePartition coreKind).mass (x ∘ f) A =
      ∑ a ∈ (typePartition kind).block A, if a ∈ Finset.univ.image f then x a else 0 := by
    rw [TypePartition.mass, ← Finset.sum_filter, ← core_block_image kind coreKind f hk A]
    exact (Finset.sum_image (fun i _ j _ h => hf h)).symm
  have hsum : (typePartition kind).mass (outsideWeight (Finset.univ.image f) x) A +
      (typePartition coreKind).mass (x ∘ f) A = (typePartition kind).mass x A := by
    rw [hc, TypePartition.mass, TypePartition.mass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ Finset.univ.image f <;> simp [outsideWeight, ha]
  linarith

end TuranUniversality.StructuralThree.PhysicalSubcoreExterior

namespace TuranUniversality.StructuralThree.ActualCoreComparison.Witness

open scoped BigOperators
open CompletedProfile PhysicalSubcoreExterior

universe u v w a b c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Core : Type a} {Data : Type b} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Core] [DecidableEq Core] [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules} {P : SaturatedPresentation S Core Components}
  {o : Core} {kind : Data → Kinds} {p : Data} {z : Roots → ℝ} {x : Data → ℝ}
  {κ value : ℝ} {D : Modules → ℝ}
  (C : ActualCoreComparison.Witness P o kind p z x κ value D)

noncomputable def exteriorWeights : Data → ℝ :=
  outsideWeight (Finset.univ.image C.embedding) x

theorem exteriorWeights_nonneg (hx : ∀ a, 0 ≤ x a) : ∀ a, 0 ≤ C.exteriorWeights a :=
  outsideWeight_nonneg _ x hx

theorem exteriorWeights_sum_le (hx : ∀ a, 0 ≤ x a) :
    ∑ a, C.exteriorWeights a ≤ ∑ a, x a := outsideWeight_sum_le _ x hx

@[simp] theorem exteriorWeights_core (i : Core) : C.exteriorWeights (C.embedding i) = 0 :=
  outsideWeight_of_mem _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem exteriorWeights_payload : C.exteriorWeights p = 0 := by
  simpa only [C.payload_eq] using C.exteriorWeights_core o

/-- Each reservoir coordinate is the mass of the actual exterior of the
same type, rather than a newly chosen redistribution. -/
theorem reservoir_eq_exterior (A : Kinds) :
    reservoir C.weights A = (typePartition kind).mass C.exteriorWeights A := by
  rw [C.reservoir_eq]
  exact (type_mass_eq kind P.kind C.embedding C.embedding.injective C.kind_eq x A).symm

/-- Exact closure is an equality of the literal original defect operators
for every weighting, with the actual injected core removed. -/
def ExactExterior (Dfull : (Data → ℝ) → Modules → ℝ) : Prop :=
  ∀ y e, Dfull y e = (P.relation e).defect (y ∘ C.embedding) +
    Dfull (outsideWeight (Finset.univ.image C.embedding) y) e

theorem exterior_defect_eq (Dfull : (Data → ℝ) → Modules → ℝ)
    (hD : ∀ e, D e = Dfull x e) (hclosed : C.ExactExterior Dfull) :
    (∑ e, Dfull C.exteriorWeights e) =
      ∑ e, (D e - (P.relation e).defect (x ∘ C.embedding)) := by
  apply Finset.sum_congr rfl
  intro e _
  have h := hclosed x e
  rw [hD e]
  change Dfull x e = (P.relation e).defect (x ∘ C.embedding) + Dfull C.exteriorWeights e at h
  linarith

theorem exterior_defect_le_deficit (Dfull : (Data → ℝ) → Modules → ℝ)
    (hD : ∀ e, D e = Dfull x e) (hclosed : C.ExactExterior Dfull)
    (F γ : ℝ) (hZ : ∀ e, 2 * γ ≤ S.moduleWeight z e)
    (hF : score P o κ C.weights ≤ F) :
    γ * (∑ e, Dfull C.exteriorWeights e) ≤ F - value := by
  rw [C.exterior_defect_eq Dfull hD hclosed]
  exact C.defect_excess_le_deficit F γ hZ hF

end TuranUniversality.StructuralThree.ActualCoreComparison.Witness
