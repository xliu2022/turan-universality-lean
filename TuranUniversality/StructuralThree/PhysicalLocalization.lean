module

public import TuranUniversality.StructuralThree.AmbiguousScore
public import TuranUniversality.StructuralThree.CappedFineLocalization
public import TuranUniversality.StructuralThree.MacroMaximum
public import TuranUniversality.StructuralThree.LocalizationCoordinates

@[expose] public section

/-! # Fine localization of actual physical presentations

The finite graph score is bounded by the proved capped envelope with its
actual physical defects, ambiguous atomic diagonal, and missing-edge weight.
The scalar localization theorem therefore controls the original vertex
weights and their actual type masses. Both reference-height and actual
macro-maximum-height versions retain all explicit numerical thresholds.
-/

namespace TuranUniversality.StructuralThree.AmbiguousModel

open scoped BigOperators
open Weighted

universe u v w t c a

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Declared : Type t} {Components : Type c} {Amb : Type a}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Declared] [DecidableEq Declared] [Fintype Components]
  [Fintype Amb] [DecidableEq Amb]
  {S : ScalarData Roots Kinds Modules}

/-- Fine localization of an actual compatible graph in the reference-height
strip. The mass and error in the conclusion come from its physical weights. -/
theorem fine_localization_near_reference
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hI : ∀ b, 2 ≤ (I b).card)
    (hmass : rootMass z + ((∑ d, x d) + (∑ b, a b)) = 1)
    (hε : 0 < ε) (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hgap : J.lagrangian ≤ 1 - 6 * ε)
    (hnear : S.phi S.referenceRoots S.referenceTypes - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a))) :
    (∑ d, x d) + (∑ b, a b) ≤ S.localizationRadius L ε / (Fintype.card Roots : ℝ) ∧
    localizationError z ((typePartition P.kind).mass x) (fullDefect P I J M z x a) ≤
      S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hcap := edgePolynomial_le_cappedScore_of_sublinks P I J M hdecl hamb hlinks hinner
    z x a ε hq hz hx ha hI hgap
  simpa only [typeMass_mass] using
    S.fine_localization_near_reference z ((typePartition P.kind).mass x) (∑ b, a b)
      (fullDefect P I J M z x a) ε
      (M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a))) L hm hz
      (mass_nonneg P.kind x hx) (Finset.sum_nonneg fun b _ => ha b)
      (fullDefect_nonneg P I J M z x a hz hx ha)
      (by simpa only [typeMass_mass] using hmass) hε hεm hL hlarge hsize hquartic hcap hnear

variable [Nonempty (Roots ⊕ Kinds)]

/-- Being within q⁻³ below the attained macro maximum implies fine
localization for the actual compatible finite graph. -/
theorem fine_localization_near_maximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hI : ∀ b, 2 ≤ (I b).card)
    (hmass : rootMass z + ((∑ d, x d) + (∑ b, a b)) = 1)
    (hε : 0 < ε) (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hgap : J.lagrangian ≤ 1 - 6 * ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a))) :
    (∑ d, x d) + (∑ b, a b) ≤ S.localizationRadius L ε / (Fintype.card Roots : ℝ) ∧
    localizationError z ((typePartition P.kind).mass x) (fullDefect P I J M z x a) ≤
      S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hmq : Fintype.card Kinds ≤ Fintype.card Roots := by omega
  apply fine_localization_near_reference P I J M hdecl hamb hlinks hinner
    z x a ε L hm hz hx ha hI hmass hε hεm hL hlarge hsize hquartic hgap
  exact (sub_le_sub_right (S.reference_le_macroMaximum hq hmq) _).trans hnear

/-- At explicit additional thresholds, every actual root weight and every
actual declared type mass lies strictly inside the localization window. -/
theorem pointwise_strict_margins_near_maximum
    (P : SaturatedPresentation S Declared Components)
    (I : Amb → Finset Kinds) (J : RGraph (Declared ⊕ Amb) 3)
    (M : RootedModel Roots (Declared ⊕ Amb))
    (hdecl : ∀ d, P.kind d ∈ S.codes.candidates M (Sum.inl d))
    (hamb : ∀ b, I b ⊆ S.codes.candidates M (Sum.inr b))
    (hlinks : ∀ r, M.dataLink r ⊆ AmbiguousPairs.link (P.dataLink r))
    (hinner : M.dataTriples ⊆ J.edges)
    (z : Roots → ℝ) (x : Declared → ℝ) (a : Amb → ℝ) (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ d, 0 ≤ x d) (ha : ∀ b, 0 ≤ a b)
    (hI : ∀ b, 2 ≤ (I b).card)
    (hmass : rootMass z + ((∑ d, x d) + (∑ b, a b)) = 1)
    (hε : 0 < ε) (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hgap : J.lagrangian ≤ 1 - 6 * ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤
      M.toRGraph.edgePolynomial (Sum.elim z (Sum.elim x a)))
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    (∀ r, 15 / (16 * (Fintype.card Roots : ℝ)) < z r ∧
      z r < 17 / (16 * (Fintype.card Roots : ℝ))) ∧
    ∀ A, 7 / (16 * (Fintype.card Roots : ℝ)) < (typePartition P.kind).mass x A ∧
      (typePartition P.kind).mass x A < 9 / (16 * (Fintype.card Roots : ℝ)) := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hq : 0 < Fintype.card Roots := by omega
  have hfine := fine_localization_near_maximum P I J M hdecl hamb hlinks hinner
    z x a ε L hm hz hx ha hI hmass hε hεm hL hlarge hsize hquartic hgap hnear
  exact LocalizationCoordinates.pointwise_strict_margins z ((typePartition P.kind).mass x)
    (∑ b, a b) (fullDefect P I J M z x a) (S.localizationRadius L ε)
    (S.localizationBudget L ε) hq hm (mass_nonneg P.kind x hx)
    (Finset.sum_nonneg fun b _ => ha b) (fullDefect_nonneg P I J M z x a hz hx ha)
    (by simpa only [typeMass_mass] using hmass)
    (by simpa only [typeMass_mass] using hfine.1) hfine.2 hrootSize htypeSize

end TuranUniversality.StructuralThree.AmbiguousModel
