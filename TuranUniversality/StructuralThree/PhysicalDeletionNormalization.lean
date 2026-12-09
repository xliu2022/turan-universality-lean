module

public import TuranUniversality.StructuralThree.PhysicalDeletionPolynomial
public import TuranUniversality.StructuralThree.InnerNormalizationScaling
public import TuranUniversality.StructuralThree.AmbiguityLocalization
public import TuranUniversality.StructuralThree.AmbiguousScore

@[expose] public section

/-! # Deletion on the original physical carrier

The deleted weighting sets ambiguous vertices to zero and renormalizes all
retained vertices. The normalized inner weights on the declared support are
exactly preserved, including the zero-inner-mass case.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted AmbiguityDeletion

universe u v w t c a

theorem innerWeights_congr_on {V : Type u} [DecidableEq V]
    (U : Finset V) (x y : V → ℝ) (hxy : ∀ v ∈ U, x v = y v) :
    innerWeights U x = innerWeights U y := by
  have hm : innerMass U x = innerMass U y := Finset.sum_congr rfl hxy
  funext v
  unfold innerWeights
  rw [hm]
  by_cases hv : v ∈ U
  · simp only [ite_eq_left hv, hxy v hv]
  · simp only [ite_eq_right hv]

namespace PhysicalDeletionPolynomial

variable {Roots : Type u} {Declared : Type t} {Amb : Type a}

noncomputable def deletedData (x : Declared → ℝ) (w : ℝ) : Declared ⊕ Amb → ℝ :=
  Sum.elim (normalize x w) (fun _ => 0)

noncomputable def deletedWeights (z : Roots → ℝ) (x : Declared → ℝ) (w : ℝ) :
    Roots ⊕ (Declared ⊕ Amb) → ℝ :=
  Sum.elim (normalize z w) (deletedData x w)

theorem path_at_original (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (w : ℝ) (hw : 0 < w) (hw1 : w < 1) :
    pathWeights (normalize z w) (normalize x w) (fun j => b j / w) w =
      Sum.elim z (Sum.elim x b) := by
  have hw0 := ne_of_gt hw
  have hc := ne_of_gt (sub_pos.mpr hw1)
  funext v
  cases v with
  | inl r =>
    simp only [pathWeights, Sum.elim_inl, AmbiguityDeletion.normalize]
    exact mul_div_cancel₀ (z r) hc
  | inr d =>
    cases d with
    | inl d =>
      simp only [pathWeights, Sum.elim_inl, Sum.elim_inr, AmbiguityDeletion.normalize]
      exact mul_div_cancel₀ (x d) hc
    | inr j =>
      simp only [pathWeights, Sum.elim_inr]
      exact mul_div_cancel₀ (b j) hw0

theorem path_at_zero (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (w : ℝ) :
    pathWeights (normalize z w) (normalize x w) b 0 = deletedWeights z x w := by
  funext v
  cases v with
  | inl r => simp [pathWeights, deletedWeights]
  | inr d =>
    cases d <;> simp [pathWeights, deletedWeights, deletedData]

theorem deletedWeights_at_zero (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ)
    (hb : ∀ j, b j = 0) :
    deletedWeights z x 0 = Sum.elim z (Sum.elim x b) := by
  funext v
  cases v with
  | inl r => simp [deletedWeights, AmbiguityDeletion.normalize]
  | inr d =>
    cases d <;> simp [deletedWeights, deletedData, AmbiguityDeletion.normalize, hb]

variable [Fintype Roots] [Fintype Declared] [Fintype Amb]

theorem normalized_ambiguous_mass (b : Amb → ℝ) (hw : (∑ j, b j) ≠ 0) :
    (∑ j, b j / (∑ i, b i)) = 1 := by
  rw [← Finset.sum_div, div_self hw]

theorem deletedWeights_probability (z : Roots → ℝ) (x : Declared → ℝ) (w : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hw : w < 1)
    (hmass : rootMass z + ((∑ d, x d) + w) = 1) :
    ProbabilityWeights (deletedWeights (Amb := Amb) z x w) := by
  refine ⟨?_, ?_⟩
  · intro v
    cases v with
    | inl r => exact normalize_nonneg z w hz hw r
    | inr d =>
      cases d with
      | inl d => exact normalize_nonneg x w hx hw d
      | inr j => exact le_rfl
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simpa only [deletedWeights, deletedData, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
      add_zero, rootMass, typeMass] using normalize_mass z x w hw hmass

variable [DecidableEq Declared] [DecidableEq Amb]

omit [Fintype Roots] [Fintype Amb] in
theorem declared_inner_weights_preserved (x : Declared → ℝ) (b : Amb → ℝ)
    (w : ℝ) (hw : w ≠ 1) :
    innerWeights DeclaredInnerSupport.vertices (deletedData (Amb := Amb) x w) =
      innerWeights DeclaredInnerSupport.vertices (Sum.elim x b) := by
  have hc : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  calc
    _ = innerWeights DeclaredInnerSupport.vertices
        (fun v => Sum.elim x b v / (1 - w)) := by
      apply innerWeights_congr_on
      intro v hv
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hv
      rfl
    _ = _ := innerWeights_div _ _ _ hc

omit [Fintype Roots] [Fintype Amb] in
theorem declared_inner_coefficient_preserved {r : ℕ} (J : RGraph (Declared ⊕ Amb) r)
    (x : Declared → ℝ) (b : Amb → ℝ) (w : ℝ) (hw : w ≠ 1) :
    innerCoefficient J DeclaredInnerSupport.vertices (deletedData (Amb := Amb) x w) =
      innerCoefficient J DeclaredInnerSupport.vertices (Sum.elim x b) := by
  unfold innerCoefficient
  rw [declared_inner_weights_preserved x b w hw]

end PhysicalDeletionPolynomial

namespace AmbiguousModel

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb] [Nonempty (Roots ⊕ Kinds)]
  {S : ScalarData Roots Kinds Modules}

/-- A high actual graph score leaves positive retained mass, before any
normalization or deletion path is chosen. -/
theorem ambiguous_mass_lt_one_of_high_score
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (b : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (hb : ∀ j, 0 ≤ b j)
    (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, b j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card) (hJ : J.lagrangian ≤ 6 * u)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))) : (∑ j, b j) < 1 := by
  have hcap := edgePolynomial_le_cappedScore_of_sublinks P I J M hdecl hamb hlinks hinner
    z x b ε h.roots_pos hz hx hb hI (by linarith : J.lagrangian ≤ 1 - 6 * ε)
  have hfine := S.ambiguity_direction_margin ε L h z ((typePartition P.kind).mass x)
    (∑ j, b j) (fullDefect P I J M z x b)
    (M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x b))) hz (mass_nonneg P.kind x hx)
    (Finset.sum_nonneg fun j _ => hb j) (fullDefect_nonneg P I J M z x b hz hx hb)
    (by simpa only [typeMass_mass] using hmass) hcap hnear
  have hq : (0 : ℝ) < Fintype.card Roots := by exact_mod_cast h.roots_pos
  have hv : 0 < typeMass ((typePartition P.kind).mass x) :=
    (by positivity : (0 : ℝ) < 3 / ((Fintype.card Roots : ℝ) + 3)).trans hfine.1
  rw [typeMass_mass] at hv
  have hs : 0 ≤ rootMass z := Finset.sum_nonneg fun r _ => hz r
  linarith

end AmbiguousModel

end TuranUniversality.StructuralThree
