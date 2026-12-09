module

public import TuranUniversality.StructuralThree.AmbiguousPhysicalRigidity
public import TuranUniversality.StructuralThree.PhysicalZeroDefect

@[expose] public section

/-! # The actual equality structure after removing ambiguity

For an inner graph supported on ambiguous vertices, equality is equivalent
to vanishing ambiguous weights, the unique actual macro weights, and zero
physical and missing-edge defects. At equality every root weight and every
type's total mass is positive. The actual relations in nonempty root modules
therefore satisfy their concrete matching or star balance conditions.
-/

namespace TuranUniversality.StructuralThree.AmbiguousModel

open scoped BigOperators
open Weighted

universe u v w t c b

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb] [Nonempty (Roots ⊕ Kinds)]
  {S : ScalarData Roots Kinds Modules}

/-- Complete equality criterion for the actual compatible graph. -/
theorem edgePolynomial_eq_macroMaximum_iff
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityRigidityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u) :
    M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) = S.macroMaximum ↔
      (∀ j, a j = 0) ∧ Sum.elim z ((typePartition P.kind).mass x) = S.maximumWeights ∧
        P.weightedDefect z x = 0 ∧ saturationLoss P I J M z x a = 0 := by
  constructor
  · intro hscore
    obtain ⟨hazero, _, hphi, hweighted, hsaturation⟩ :=
      rigidity_of_eq_macroMaximum P I J M ε L h.toAmbiguityThresholds
        hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ hscore
    have hwzero : (∑ j, a j) = 0 := by simp [hazero]
    have hm : rootMass z + (typeMass ((typePartition P.kind).mass x) + ∑ j, a j) = 1 := by
      rw [typeMass_mass]
      exact hmass
    have hweights := (S.cappedAmbiguousScore_eq_iff_maximumWeights ε L h
      z ((typePartition P.kind).mass x) (∑ j, a j) u hz (mass_nonneg P.kind x hx)
      (Finset.sum_nonneg fun j _ => ha j) hu0 hu hm).mp
        (by simpa only [hwzero, ScalarData.cappedAmbiguousScore_zero] using hphi)
    exact ⟨hazero, hweights.2, hweighted, hsaturation⟩
  · rintro ⟨hazero, hweights, hweighted, hsaturation⟩
    have hwzero : (∑ j, a j) = 0 := by simp [hazero]
    have hi := AmbiguousInnerSupport.edgePolynomial_eq_zero_of_mass_zero J hU x a ha hwzero
    have hfull : fullDefect P I J M z x a = 0 := by
      simp [fullDefect, totalDefect, hweighted, hsaturation, hazero]
    have hphi : S.phi z ((typePartition P.kind).mass x) = S.macroMaximum := by
      change S.jointPhi (Sum.elim z ((typePartition P.kind).mass x)) = S.macroMaximum
      rw [hweights]
      rfl
    rw [edgePolynomial_eq_sub_fullDefect P I J M hdecl hamb hlinks hinner, hfull, hi]
    simpa [ScalarData.ambiguousPhi, hazero] using hphi

/-- Positivity concerns roots and type totals. Actual data vertices may have
zero weight; their relations obey the proved concrete balance conditions. -/
theorem positive_aggregate_and_balanced_of_eq_macroMaximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (ε : ℝ) (L : ℕ) (h : AmbiguityRigidityThresholds S ε L)
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ j, I j ⊆ S.codes.candidates M (Sum.inr j))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (u : ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ j, 0 ≤ a j)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 6 - ε)
    (hmass : rootMass z + ((∑ d, x d) + ∑ j, a j) = 1)
    (hI : ∀ j, 2 ≤ (I j).card)
    (hU : ∀ e ∈ J.edges, e ⊆ AmbiguousInnerSupport.support Declared Amb)
    (hJ : J.lagrangian ≤ 6 * u)
    (hscore : M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)) = S.macroMaximum) :
    (∀ r, 0 < z r) ∧ (∀ A, 0 < (typePartition P.kind).mass x A) ∧
      ∀ e, (S.moduleRoots e).Nonempty → (P.relation e).BalancedWeights x := by
  have hstructure := (edgePolynomial_eq_macroMaximum_iff P I J M ε L h
    hdecl hamb hlinks hinner z x a u hz hx ha hu0 hu hmass hI hU hJ).mp hscore
  have hposmax := S.maximizer_positive S.maximumWeights ε L S.maximumWeights_probability rfl
    h.kinds_pos h.epsilon_pos h.epsilon_le h.epsilon_mass h.module_bound
    h.reference_size h.localization_size h.quartic_size h.root_window h.type_window
  have hpos : ∀ i, 0 < Sum.elim z ((typePartition P.kind).mass x) i := by
    rw [hstructure.2.1]
    exact hposmax
  have hzpos : ∀ r, 0 < z r := fun r => hpos (Sum.inl r)
  have hypos : ∀ A, 0 < (typePartition P.kind).mass x A := fun A => hpos (Sum.inr A)
  refine ⟨hzpos, hypos, ?_⟩
  intro e he
  exact P.relation_balanced_of_pos_roots z x hzpos hstructure.2.2.1 e he

end TuranUniversality.StructuralThree.AmbiguousModel
