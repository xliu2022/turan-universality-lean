module

public import TuranUniversality.StructuralSuspension.RoleFailures
public import TuranUniversality.StructuralSuspension.Canonical
public import TuranUniversality.StructuralSuspension.FixedRootFrameBound
public import TuranUniversality.Structural.SamplingProducts
public import TuranUniversality.Structural.WeightedProfiles

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # The continuous profile map of balanced suspensions

Each finite test is expanded over all assignments of its vertices to the
root roles and the data role. A legal assignment contributes the weighted
homomorphism coordinate of its actual projected three-graph. The projection
retains the full test carrier, including vertices assigned root roles, so
all isolated vertices are handled by the normalized independent samples.

The resulting finite linear combination defines a continuous map on the
entire profile space. Its value on every finite probability-weighted graph
is exactly the profile of the balanced suspension.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralSuspension.SuspensionProfiles

open Density Partition

universe u v
variable {U : Type u} {V : Type v} {s : ℕ}

/-- A role sample selects a fixed root or the independently sampled data vertex. -/
def sampleVertex : Role s × V → Fin s ⊕ V
  | (.inl i, _) => .inl i
  | (.inr _, v) => .inr v

def sampleMap (θ : U → Role s) (f : U → V) (u : U) : Fin s ⊕ V :=
  sampleVertex (θ u, f u)

theorem sampleMap_eq_fixedRootMap (θ : U → Role s) (f : U → V) :
    sampleMap θ f = fixedRootMap s f ∘ collapse θ := by
  funext u
  cases h : θ u <;> simp [sampleMap, sampleVertex, fixedRootMap, collapse, h]

@[simp] theorem sampleMap_eq_inl (θ : U → Role s) (f : U → V) (u : U) (i : Fin s) :
    sampleMap θ f u = .inl i ↔ θ u = .inl i := by
  cases h : θ u <;> simp [sampleMap, sampleVertex, h]

variable [DecidableEq U] [DecidableEq V]

/-- Once the role profile is legal, sampling sends the actual outer edge
to the suspension of its sampled data triple. -/
theorem sampleMap_image (θ : U → Role s) (f : U → V) (e : Finset U)
    (hfit : EdgeFits θ e) :
    e.image (sampleMap θ f) = RGraph.suspendEdge s ((dataOf θ e).image f) := by
  obtain ⟨d, _, hd⟩ := hfit
  rw [dataOf_eq_of_image_eq θ e d hd, sampleMap_eq_fixedRootMap,
    ← Finset.image_image, hd, suspendEdge_image_fixedRootMap]

/-- The finite role constraint is independent of the target data graph. -/
def Fits (A : RGraph U (s + 3)) (θ : U → Role s) : Prop :=
  ∀ e ∈ A.edges, EdgeFits θ e

/-- Ordinary homomorphisms into a suspension are exactly legal role
assignments together with homomorphisms of the actual projected triples. -/
theorem isHom_sampleMap_iff (A : RGraph U (s + 3)) (J : RGraph V 3)
    (θ : U → Role s) (f : U → V) :
    A.IsHom (J.suspension s) (sampleMap θ f) ↔
      Fits A θ ∧ (projected A θ).IsHom J f := by
  constructor
  · intro h
    have hfits : Fits A θ := by
      intro e he
      have hroots : ∀ i : Fin s, ∃ u ∈ e, θ u = .inl i := by
        intro i
        obtain ⟨u, hu, hui⟩ := Finset.mem_image.mp
          (RGraph.root_mem_suspension_edge (h e he) i)
        exact ⟨u, hu, (sampleMap_eq_inl θ f u i).mp hui⟩
      have him := collapse_image_of_roots θ e hroots
      have hinj : Set.InjOn (collapse θ) e := by
        intro a ha b hb hab
        apply h.injOn_edge he ha hb
        rw [sampleMap_eq_fixedRootMap]
        exact congrArg (fixedRootMap s f) hab
      have hc := congrArg Finset.card him
      rw [Finset.card_image_of_injOn hinj, A.uniform e he, RGraph.suspendEdge_card] at hc
      exact ⟨dataOf θ e, by omega, him⟩
    refine ⟨hfits, ?_⟩
    intro d hd
    obtain ⟨_, e, he, rfl⟩ := (mem_projected A θ d).mp hd
    have hs := h e he
    rw [sampleMap_image θ f e (hfits e he)] at hs
    obtain ⟨a, ha, hae⟩ := (J.mem_suspension s _).mp hs
    exact (RGraph.suspendEdge_injective s hae) ▸ ha
  · rintro ⟨hfits, hf⟩
    rw [sampleMap_eq_fixedRootMap]
    exact (fixedRootMap_isHom s (projected A θ) J f hf).comp
      ((hom_projected_iff_edgeFits A θ).mpr hfits)

instance (A : RGraph U (s + 3)) (θ : U → Role s) : Decidable (Fits A θ) :=
  decidable_of_iff (A.IsHom ((projected A θ).suspension s) (collapse θ))
    (hom_projected_iff_edgeFits A θ)

theorem homIndicator_sampleMap (A : RGraph U (s + 3)) (J : RGraph V 3)
    (θ : U → Role s) (f : U → V) :
    A.homIndicator (J.suspension s) (sampleMap θ f) =
      if Fits A θ then (projected A θ).homIndicator J f else 0 := by
  classical
  unfold RGraph.homIndicator
  simp only [isHom_sampleMap_iff]
  by_cases h : Fits A θ <;> simp [h]

variable [Fintype U] [Fintype V]

/-- Balanced role masses: each root has mass `1/(s+3)` and the full data
part has mass `3/(s+3)`. -/
noncomputable def roleWeight (s : ℕ) : Role s → ℝ :=
  Sum.elim (fun _ => (s + 3 : ℝ)⁻¹) (fun _ => 3 / (s + 3 : ℝ))

theorem roleWeight_probability (s : ℕ) : ProbabilityWeights (roleWeight s) := by
  refine ⟨?_, ?_⟩
  · intro j
    cases j <;> simp only [roleWeight, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · simp only [roleWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
      nsmul_eq_mul, Nat.cast_one, one_mul]
    have hr : (s + 3 : ℝ) ≠ 0 := by positivity
    field_simp

/-- Independent role and data sampling gives the exact balanced
suspension weighting; discarded root data samples integrate to one. -/
theorem sample_pushforward (s : ℕ) (x : V → ℝ) (hx : ∑ v, x v = 1) :
    pushforwardWeight (sampleVertex (s := s))
        (fun p : Role s × V => roleWeight s p.1 * x p.2) =
      RGraph.suspensionWeights s x := by
  classical
  have hsum (w : Fin s ⊕ V) :
      pushforwardWeight (sampleVertex (s := s))
          (fun p : Role s × V => roleWeight s p.1 * x p.2) w =
        ∑ p : Role s × V, if sampleVertex p = w then roleWeight s p.1 * x p.2 else 0 := by
    unfold pushforwardWeight
    rw [← Finset.sum_subtype
      (Finset.univ.filter (fun p : Role s × V => sampleVertex p = w))
      (p := fun p : Role s × V => sampleVertex p = w)
      (by intro p; simp) (fun p => roleWeight s p.1 * x p.2)]
    rw [Finset.sum_filter]
  funext w
  cases w with
  | inl i =>
    rw [hsum]
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sampleVertex,
      roleWeight, RGraph.suspensionWeights, ← Finset.mul_sum, hx]
  | inr v =>
    rw [hsum]
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sampleVertex,
      roleWeight, RGraph.suspensionWeights]

/-- A finite linear combination of inner coordinates for a finite outer test. -/
noncomputable def coordinate (A : RGraph U (s + 3)) (W : RGraph U 3 → ℝ) : ℝ := by
  classical
  exact weightedMean (roleWeight s)
    (fun θ => if Fits A θ then W (projected A θ) else 0)

theorem continuous_coordinate (A : RGraph U (s + 3)) : Continuous (coordinate A) := by
  classical
  unfold coordinate weightedMean
  apply continuous_finsetSum
  intro θ _
  apply Continuous.mul continuous_const
  by_cases h : Fits A θ
  · simpa only [ite_eq_left h] using (continuous_apply (projected A θ))
  · simp only [ite_eq_right h]
    exact continuous_const

/-- The expansion is exact for every finite data graph and every
normalized real weighting, including zero vertex weights. -/
theorem weightedHomDensity_suspension (A : RGraph U (s + 3)) (J : RGraph V 3)
    (x : V → ℝ) (hx : ∑ v, x v = 1) :
    A.weightedHomDensity (J.suspension s) (RGraph.suspensionWeights s x) =
      coordinate A (fun K => K.weightedHomDensity J x) := by
  classical
  unfold coordinate RGraph.weightedHomDensity
  rw [← sample_pushforward s x hx, ← weightedMean_pushforward, weightedMean_product]
  apply weightedMean_congr
  intro θ
  change weightedMean x (fun f => A.homIndicator (J.suspension s) (sampleMap θ f)) = _
  simp_rw [homIndicator_sampleMap]
  by_cases h : Fits A θ
  · simp only [ite_eq_left h]
  · simp [h, weightedMean]

/-- The balanced suspension transformation on the entire product space
of finite labelled homomorphism coordinates. -/
noncomputable def profileMap (s : ℕ) (W : SetFamily.Profile 3) :
    SetFamily.Profile (s + 3) :=
  fun A => coordinate A.2 (fun K => W ⟨A.1, K⟩)

theorem continuous_profileMap (s : ℕ) : Continuous (profileMap s) := by
  classical
  apply continuous_pi
  intro A
  exact (continuous_coordinate A.2).comp (by fun_prop)

theorem profileMap_weightedProfile (s : ℕ) (J : RGraph V 3)
    (x : V → ℝ) (hx : ProbabilityWeights x) :
    profileMap s (SetFamily.weightedProfile J x) =
      SetFamily.weightedProfile (J.suspension s) (RGraph.suspensionWeights s x) := by
  funext A
  exact (weightedHomDensity_suspension A.2 J x hx.2).symm

end TuranUniversality.StructuralSuspension.SuspensionProfiles
