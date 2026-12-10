module

public import TuranUniversality.StructuralThree.CompletedProfile

/-!
# Retaining an actual injected core and aggregating its exterior by type

The comparison vector keeps every original root and every selected core
weight.  Its reservoir at each type is exactly the original type mass
minus the injected core's mass.  Injectivity and actual type preservation
prove nonnegativity and exact total mass.  The score comparison then uses
the proved module-by-module defect bounds.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.CoreReservoirComparison

open scoped BigOperators
open Weighted CompletedProfile

universe u v w a b c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Core : Type a} {Data : Type b} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Core] [DecidableEq Core] [Fintype Data] [DecidableEq Data] [Fintype Components]

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] [Fintype Components] in
theorem core_type_mass_le (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (hf : Function.Injective f) (hk : ∀ a, kind (f a) = coreKind a)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (A : Kinds) :
    (typePartition coreKind).mass (x ∘ f) A ≤ (typePartition kind).mass x A := by
  have hsub : ((typePartition coreKind).block A).image f ⊆ (typePartition kind).block A := by
    rintro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_typePartition kind A (f i)).mpr ((hk i).trans ((mem_typePartition coreKind A i).mp hi))
  rw [TypePartition.mass, TypePartition.mass]
  calc
    (∑ i ∈ (typePartition coreKind).block A, (x ∘ f) i) =
        ∑ a ∈ ((typePartition coreKind).block A).image f, x a :=
      (Finset.sum_image (fun i _ j _ h => hf h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hx a)

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] [Fintype Components] in
noncomputable def weights (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (z : Roots → ℝ) (x : Data → ℝ) : Coord Roots Core Kinds → ℝ :=
  Sum.elim z (Sum.elim (x ∘ f)
    (fun A => (typePartition kind).mass x A - (typePartition coreKind).mass (x ∘ f) A))

omit [Fintype Roots] [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] [Fintype Components] in
theorem aggregate_weights (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (z : Roots → ℝ) (x : Data → ℝ) :
    aggregate coreKind (weights kind coreKind f z x) = (typePartition kind).mass x := by
  funext A
  change (typePartition coreKind).mass (x ∘ f) A +
    ((typePartition kind).mass x A - (typePartition coreKind).mass (x ∘ f) A) = _
  ring

omit [DecidableEq Roots] [Fintype Modules] [DecidableEq Modules] [Fintype Components] in
theorem weights_probability (kind : Data → Kinds) (coreKind : Core → Kinds)
    (f : Core → Data) (hf : Function.Injective f) (hk : ∀ a, kind (f a) = coreKind a)
    (z : Roots → ℝ) (x : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z x)) :
    ProbabilityWeights (weights kind coreKind f z x) := by
  constructor
  · intro v
    rcases v with r | a | A
    · exact hp.1 (.inl r)
    · exact hp.1 (.inr (f a))
    · exact sub_nonneg.mpr (core_type_mass_le kind coreKind f hf hk x (fun a => hp.1 (.inr a)) A)
  · rw [← total_mass coreKind, aggregate_weights, typeMass_mass]
    simpa only [Fintype.sum_sum_type, rootMass, root, weights, Sum.elim_inl, Sum.elim_inr] using hp.2

variable {S : ScalarData Roots Kinds Modules}

theorem score_weights (P : SaturatedPresentation S Core Components) (o : Core)
    (kind : Data → Kinds) (f : Core → Data) (z : Roots → ℝ) (x : Data → ℝ) (κ : ℝ) :
    score P o κ (weights kind P.kind f z x) =
      S.phi z ((typePartition kind).mass x) - P.weightedDefect z (x ∘ f) + κ * (x (f o))^3 := by
  rw [score, aggregate_weights]
  rfl

/-- The raw defect bounds retain each physical module separately. -/
theorem score_le_completed (P : SaturatedPresentation S Core Components) (o : Core)
    (kind : Data → Kinds) (f : Core → Data) (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (D : Modules → ℝ) (κ value : ℝ)
    (hD : ∀ e, (P.relation e).defect (x ∘ f) ≤ D e)
    (hv : value ≤ S.phi z ((typePartition kind).mass x) - (∑ e, S.moduleWeight z e * D e) / 2 +
      κ * (x (f o))^3) :
    value ≤ score P o κ (weights kind P.kind f z x) := by
  have hpen : P.weightedDefect z (x ∘ f) ≤ (∑ e, S.moduleWeight z e * D e) / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hD e)
      (Finset.sum_nonneg fun r _ => hz r))
  rw [score_weights]
  linarith

/-- Once the completed value is bounded by F, every nonnegative physical
defect excess is bounded by the original score deficit. -/
theorem defect_excess_le_deficit (P : SaturatedPresentation S Core Components) (o : Core)
    (kind : Data → Kinds) (f : Core → Data) (z : Roots → ℝ) (x : Data → ℝ)
    (D : Modules → ℝ) (κ value F γ : ℝ)
    (hD : ∀ e, (P.relation e).defect (x ∘ f) ≤ D e)
    (hZ : ∀ e, 2 * γ ≤ S.moduleWeight z e)
    (hv : value ≤ S.phi z ((typePartition kind).mass x) - (∑ e, S.moduleWeight z e * D e) / 2 +
      κ * (x (f o))^3)
    (hF : score P o κ (weights kind P.kind f z x) ≤ F) :
    γ * (∑ e, (D e - (P.relation e).defect (x ∘ f))) ≤ F - value := by
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun e _ =>
    mul_le_mul_of_nonneg_right (hZ e) (sub_nonneg.mpr (hD e)))
  rw [← Finset.mul_sum] at hg
  have heq : (∑ e, S.moduleWeight z e * (D e - (P.relation e).defect (x ∘ f))) =
      (∑ e, S.moduleWeight z e * D e) -
        ∑ e, S.moduleWeight z e * (P.relation e).defect (x ∘ f) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [heq] at hg
  rw [score_weights] at hF
  unfold SaturatedPresentation.weightedDefect at hF
  nlinarith only [hg, hv, hF]

end TuranUniversality.StructuralThree.CoreReservoirComparison
