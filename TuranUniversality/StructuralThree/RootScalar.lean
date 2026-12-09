module

public import TuranUniversality.Weighted.Codes
public import TuranUniversality.Weighted.Types

/-! # The actual root and type polynomial for the three-uniform construction

The code coefficients below sum the pairs permitted by genuine missing perfect
matchings.  A root is assigned to one indexed module block or to the unindexed
block.  The module correction uses the actual two finite sets of domain types.
No optimization conclusion is a field of these data.

This file establishes the root bounds and the exact centered expansion of the
V5 polynomial `phi`.  It does not assert localization or uniqueness of its
maximum, and does not identify this polynomial with an unspecified graph score.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The disjoint unions of physical types on the two sides of one module. -/
structure ModuleData (Kinds : Type v) [DecidableEq Kinds] where
  leftTypes : Finset Kinds
  rightTypes : Finset Kinds
  disjoint : Disjoint leftTypes rightTypes

namespace ModuleData

noncomputable def correction (M : ModuleData Kinds) (y : Kinds → ℝ) : ℝ :=
  (∑ A ∈ M.leftTypes ∪ M.rightTypes, (y A) ^ 2) / 2 -
    (∑ A ∈ M.leftTypes, y A) * (∑ A ∈ M.rightTypes, y A)

end ModuleData

/-- Finite combinatorial data defining the V5 macro polynomial.  `none` is the
unindexed root block.  Every missing matching stays inside the root blocks. -/
structure ScalarData (Roots : Type u) (Kinds : Type v) (Modules : Type w)
    [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds] where
  codes : CodeSystem Roots Kinds
  rootBlock : Roots → Option Modules
  modules : Modules → ModuleData Kinds
  missing_block : ∀ A p, p ∈ (codes.missing A).pairs →
    ∀ i ∈ p, ∀ j ∈ p, rootBlock i = rootBlock j

noncomputable def rootMass (z : Roots → ℝ) : ℝ := ∑ i, z i

noncomputable def typeMass (y : Kinds → ℝ) : ℝ := ∑ A, y A

def codePairs (C : CodeSystem Roots Kinds) (A : Kinds) : Finset (Finset Roots) :=
  Finset.univ.powersetCard 2 \ (C.missing A).pairs

noncomputable def codeCoefficient (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (A : Kinds) : ℝ :=
  ∑ p ∈ codePairs C A, ∏ i ∈ p, z i

/-- The actual common allowed link of a finite set of candidate types. -/
def commonCodePairs (C : CodeSystem Roots Kinds) (I : Finset Kinds) : Finset (Finset Roots) :=
  Finset.univ.powersetCard 2 |>.filter fun p => ∀ A ∈ I, p ∉ (C.missing A).pairs

noncomputable def commonCodeCoefficient (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (I : Finset Kinds) : ℝ :=
  ∑ p ∈ commonCodePairs C I, ∏ i ∈ p, z i

/-- The capped coefficient used for ambiguous type mass in V5. -/
noncomputable def ambiguityCap (z : Roots → ℝ) : ℝ :=
  min (coeffB (Fintype.card Roots) * (rootMass z) ^ 2)
    (((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
      rootVariance Finset.univ z / 2)

omit [Fintype Kinds] [DecidableEq Kinds] in
theorem codeCoefficient_square_identity (C : CodeSystem Roots Kinds)
    (z : Roots → ℝ) (A : Kinds) :
    codeCoefficient C z A =
      ((rootMass z) ^ 2 - ∑ p ∈ (C.missing A).pairs, (∑ i ∈ p, z i) ^ 2) / 2 := by
  have hc := (C.missing A).complement_weight z
  have hs := (C.missing A).sum_pair_squares z
  have he := elementary_second_identity (Finset.univ : Finset Roots) z
  change codeCoefficient C z A + (C.missing A).weight z =
    elementary Finset.univ z 2 at hc
  dsimp [rootMass]
  nlinarith

omit [Fintype Kinds] [DecidableEq Kinds] in
theorem codeCoefficient_le (C : CodeSystem Roots Kinds) (z : Roots → ℝ) (A : Kinds)
    (hq : 0 < Fintype.card Roots) :
    codeCoefficient C z A ≤ coeffB (Fintype.card Roots) * (rootMass z) ^ 2 := by
  simpa [codeCoefficient, codePairs, rootMass] using
    (C.missing A).complement_bound z (by simpa using hq)

theorem commonCodePairs_subset (C : CodeSystem Roots Kinds) (I : Finset Kinds)
    {A : Kinds} (hA : A ∈ I) : commonCodePairs C I ⊆ codePairs C A := by
  intro p hp
  obtain ⟨hp, havoid⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_sdiff.mpr ⟨hp, havoid A hA⟩

theorem commonCodeCoefficient_le (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (I : Finset Kinds) (hq : 0 < Fintype.card Roots) (hz : ∀ i, 0 ≤ z i)
    (hI : I.Nonempty) :
    commonCodeCoefficient C z I ≤ coeffB (Fintype.card Roots) * (rootMass z) ^ 2 := by
  obtain ⟨A, hA⟩ := hI
  apply le_trans _ (codeCoefficient_le C z A hq)
  exact Finset.sum_le_sum_of_subset_of_nonneg (commonCodePairs_subset C I hA)
    (fun p _ _ => Finset.prod_nonneg fun i _ => hz i)

theorem commonCodeCoefficient_le_ambiguous (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (I : Finset Kinds) (hq : 0 < Fintype.card Roots) (hz : ∀ i, 0 ≤ z i)
    (hI : 2 ≤ I.card) :
    commonCodeCoefficient C z I ≤
      ((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 +
        rootVariance Finset.univ z / 2 := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hI
  have hsub : commonCodePairs C I ⊆
      (Finset.univ.powersetCard 2 \ (C.missing A).pairs) \ (C.missing B).pairs := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨commonCodePairs_subset C I hA hp,
      (Finset.mem_filter.mp hp).2 B hB⟩
  have h := PerfectPairing.ambiguous_link_bound (C.missing A) (C.missing B) z
    (commonCodePairs C I) (by simpa using hq) (fun i _ => hz i)
    (C.disjoint A B hAB) hsub
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hcoef : coeffB (Fintype.card Roots) * (rootMass z) ^ 2 -
      (rootMass z) ^ 2 / (2 * (Fintype.card Roots : ℝ)) =
      ((Fintype.card Roots : ℝ) - 3) / (2 * Fintype.card Roots) * (rootMass z) ^ 2 := by
    unfold coeffB
    field_simp
    ring
  change commonCodeCoefficient C z I ≤ coeffB (Fintype.card Roots) * (rootMass z) ^ 2 -
    (rootMass z) ^ 2 / (2 * (Fintype.card Roots : ℝ)) + rootVariance Finset.univ z / 2 at h
  rwa [hcoef] at h

theorem commonCodeCoefficient_le_cap (C : CodeSystem Roots Kinds) (z : Roots → ℝ)
    (I : Finset Kinds) (hq : 0 < Fintype.card Roots) (hz : ∀ i, 0 ≤ z i)
    (hI : 2 ≤ I.card) : commonCodeCoefficient C z I ≤ ambiguityCap z := by
  exact le_min (commonCodeCoefficient_le C z I hq hz
    (Finset.card_pos.mp (by omega))) (commonCodeCoefficient_le_ambiguous C z I hq hz hI)

/-- The cap also bounds an actual observed root-pair link, with its actual
candidate set; no equality with the completed link is assumed. -/
theorem actual_ambiguous_rootLink_le_cap {Data : Type*} [DecidableEq Data]
    (C : CodeSystem Roots Kinds) (M : RootedModel Roots Data) (z : Roots → ℝ)
    (d : Data) (hq : 0 < Fintype.card Roots) (hz : ∀ i, 0 ≤ z i)
    (hd : C.Ambiguous M d) :
    (∑ p ∈ M.rootLink d, ∏ i ∈ p, z i) ≤ ambiguityCap z := by
  apply le_trans _ (commonCodeCoefficient_le_cap C z (C.candidates M d) hq hz hd)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, M.rootLink_uniform d p hp⟩, ?_⟩
    intro A hA hmissing
    exact Finset.disjoint_left.mp ((C.mem_candidates M d A).mp hA) hp hmissing
  · exact fun p _ _ => Finset.prod_nonneg fun i _ => hz i

theorem root_triples_bound (z : Roots → ℝ) (hq : 8 ≤ Fintype.card Roots)
    (hz : ∀ i, 0 ≤ z i) :
    elementary Finset.univ z 3 ≤
      coeffA (Fintype.card Roots) * (rootMass z) ^ 3 -
        rootMass z / 12 * rootVariance Finset.univ z := by
  simpa [rootMass] using root_triples_variance_bound (Finset.univ : Finset Roots) z
    (by simpa using hq) (fun i _ => hz i)

namespace ScalarData

def moduleRoots (S : ScalarData Roots Kinds Modules) (e : Modules) : Finset Roots :=
  Finset.univ.filter fun i => S.rootBlock i = some e

noncomputable def moduleWeight (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ)
    (e : Modules) : ℝ := ∑ i ∈ S.moduleRoots e, z i

noncomputable def correction (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) : ℝ :=
  ∑ e, S.moduleWeight z e * (S.modules e).correction y

/-- The V5 macro polynomial, from actual permitted pairs and finite modules. -/
noncomputable def phi (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) : ℝ :=
  elementary Finset.univ z 3 + (∑ A, codeCoefficient S.codes z A * y A) +
    rootMass z * elementary Finset.univ y 2 + S.correction z y

def BlockConstant (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) : Prop :=
  ∀ i j, S.rootBlock i = S.rootBlock j → z i = z j

omit [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] in
theorem codeCoefficient_blockConstant (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : S.BlockConstant z) (A : Kinds) :
    codeCoefficient S.codes z A = (rootMass z) ^ 2 / 2 - ∑ i, (z i) ^ 2 := by
  have hp : ∀ p ∈ (S.codes.missing A).pairs,
      (∑ i ∈ p, z i) ^ 2 = 2 * ∑ i ∈ p, (z i) ^ 2 := by
    intro p hp
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ((S.codes.missing A).pair_card p hp)
    have hzij := hz i j (S.missing_block A {i, j} hp i (by simp) j (by simp))
    simp [hij, hzij]
    ring
  rw [codeCoefficient_square_identity]
  have hsum : (∑ p ∈ (S.codes.missing A).pairs, (∑ i ∈ p, z i) ^ 2) =
      2 * ∑ i, (z i) ^ 2 := by
    simp_rw [Finset.sum_congr rfl hp]
    rw [← Finset.mul_sum, (S.codes.missing A).sum_cover]
  rw [hsum]
  ring

theorem root_second_moment (z : Roots → ℝ) (hq : 0 < Fintype.card Roots) :
    (∑ i, (z i) ^ 2) = rootVariance Finset.univ z +
      (rootMass z) ^ 2 / (Fintype.card Roots : ℝ) := by
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have h := second_moment_shift (Finset.univ : Finset Roots) z
    (rootMass z / (Fintype.card Roots : ℝ))
  change (∑ i, (z i) ^ 2) = rootVariance Finset.univ z +
    2 * (rootMass z / (Fintype.card Roots : ℝ)) * rootMass z -
      (Fintype.card Roots : ℝ) * (rootMass z / (Fintype.card Roots : ℝ)) ^ 2 at h
  rw [h]
  field_simp
  ring

omit [Fintype Kinds] [Fintype Modules] [DecidableEq Modules] in
theorem codeCoefficient_centered (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : S.BlockConstant z) (A : Kinds)
    (hq : 0 < Fintype.card Roots) :
    codeCoefficient S.codes z A =
      coeffB (Fintype.card Roots) * (rootMass z) ^ 2 - rootVariance Finset.univ z := by
  rw [S.codeCoefficient_blockConstant z hz A, root_second_moment z hq]
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  unfold coeffB
  field_simp
  ring

/-- The exact expansion in V5, on the block-constant subspace and the
probability hyperplane.  No positivity or maximizing assumption is needed. -/
theorem phi_centered_expansion (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (hz : S.BlockConstant z)
    (hq : 0 < Fintype.card Roots) (hmass : rootMass z + typeMass y = 1) :
    S.phi z y = coeffA (Fintype.card Roots) +
      (((Fintype.card Roots : ℝ) - 2) / (2 * (Fintype.card Roots : ℝ) ^ 2)) * typeMass y +
      (((Fintype.card Roots : ℝ) + 2) / (2 * (Fintype.card Roots : ℝ) ^ 2)) * (typeMass y) ^ 2 -
      (((Fintype.card Roots : ℝ) + 1) * ((Fintype.card Roots : ℝ) + 2) /
        (6 * (Fintype.card Roots : ℝ) ^ 2)) * (typeMass y) ^ 3 -
      rootMass z / 2 * (∑ A, (y A) ^ 2) -
      (rootMass z / 2 - rootMass z / (Fintype.card Roots : ℝ) + typeMass y) *
        rootVariance Finset.univ z + centeredCubes Finset.univ z / 3 + S.correction z y := by
  have hq0 : (Fintype.card Roots : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have he3 := root_centered_identity (Finset.univ : Finset Roots) z (by simpa using hq)
  change elementary Finset.univ z 3 = coeffA (Fintype.card Roots) * (rootMass z) ^ 3 -
    (rootMass z / 2 - rootMass z / (Fintype.card Roots : ℝ)) * rootVariance Finset.univ z +
      centeredCubes Finset.univ z / 3 at he3
  have he2 : elementary Finset.univ y 2 = ((typeMass y) ^ 2 - ∑ A, (y A) ^ 2) / 2 := by
    have h := elementary_second_identity (Finset.univ : Finset Kinds) y
    dsimp [typeMass]
    linarith
  have hs : rootMass z = 1 - typeMass y := by linarith
  unfold phi
  simp_rw [S.codeCoefficient_centered z hz _ hq]
  rw [← Finset.mul_sum, he3, he2]
  change _ + (coeffB (Fintype.card Roots) * (rootMass z) ^ 2 -
    rootVariance Finset.univ z) * typeMass y + _ + _ = _
  rw [hs]
  unfold coeffA coeffB
  field_simp
  ring

end ScalarData

end TuranUniversality.StructuralThree
