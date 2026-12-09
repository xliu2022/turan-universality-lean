module

public import TuranUniversality.StructuralThree.RootScalar
public import TuranUniversality.Hypergraph.Lagrangian

@[expose] public section

/-! # Averaging the actual root blocks

The root weights are averaged on the actual fibres of `rootBlock`.  Every
block mass, module weight, and total root mass is preserved.  The missing
perfect matchings remain inside these fibres, which makes every full-code
coefficient increase under averaging.  The genuine elementary triple sum
has a strict variance improvement when the nonempty blocks have at least
eight roots.  No optimization conclusion is assumed as part of the data.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

namespace ScalarData

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Kinds] [DecidableEq Modules]

def rootFiber (S : ScalarData Roots Kinds Modules) (b : Option Modules) : Finset Roots :=
  Finset.univ.filter fun i => S.rootBlock i = b

@[simp] theorem mem_rootFiber (S : ScalarData Roots Kinds Modules)
    (b : Option Modules) (i : Roots) : i ∈ S.rootFiber b ↔ S.rootBlock i = b := by
  simp [rootFiber]

noncomputable def blockMass (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) : ℝ := ∑ i ∈ S.rootFiber b, z i

noncomputable def blockMean (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) : ℝ :=
  S.blockMass z b / (S.rootFiber b).card

noncomputable def averageRoots (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (i : Roots) : ℝ := S.blockMean z (S.rootBlock i)

theorem averageRoots_eq_of_mem (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) {b : Option Modules} {i : Roots} (hi : i ∈ S.rootFiber b) :
    S.averageRoots z i = S.blockMean z b := by
  simp only [averageRoots, (S.mem_rootFiber b i).mp hi]

theorem averageRoots_blockConstant (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) : S.BlockConstant (S.averageRoots z) := by
  intro i j hij
  simp only [averageRoots, hij]

theorem sum_rootFiber [Fintype Modules] (S : ScalarData Roots Kinds Modules) (f : Roots → ℝ) :
    (∑ b : Option Modules, ∑ i ∈ S.rootFiber b, f i) = ∑ i, f i := by
  exact Finset.sum_fiberwise Finset.univ S.rootBlock f

theorem blockMass_averageRoots (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) :
    S.blockMass (S.averageRoots z) b = S.blockMass z b := by
  unfold blockMass
  rw [Finset.sum_congr rfl (fun i hi => S.averageRoots_eq_of_mem z hi)]
  simp only [Finset.sum_const, nsmul_eq_mul, blockMean]
  by_cases hb : (S.rootFiber b).card = 0
  · have hempty : S.rootFiber b = ∅ := Finset.card_eq_zero.mp hb
    simp [blockMass, hempty]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hb)

theorem rootMass_averageRoots [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) :
    rootMass (S.averageRoots z) = rootMass z := by
  unfold rootMass
  rw [← S.sum_rootFiber (S.averageRoots z), ← S.sum_rootFiber z]
  exact Finset.sum_congr rfl fun b _ => S.blockMass_averageRoots z b

theorem moduleWeight_averageRoots (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (e : Modules) :
    S.moduleWeight (S.averageRoots z) e = S.moduleWeight z e :=
  S.blockMass_averageRoots z (some e)

theorem correction_averageRoots [Fintype Modules] (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) :
    S.correction (S.averageRoots z) y = S.correction z y := by
  simp only [correction, S.moduleWeight_averageRoots]

theorem blockMass_nonneg (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) (b : Option Modules) : 0 ≤ S.blockMass z b :=
  Finset.sum_nonneg fun i _ => hz i

theorem blockMass_le_rootMass (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) (b : Option Modules) :
    S.blockMass z b ≤ rootMass z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hz i)

theorem averageRoots_nonneg (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) : ∀ i, 0 ≤ S.averageRoots z i := by
  intro i
  exact div_nonneg (S.blockMass_nonneg z hz _) (Nat.cast_nonneg _)

theorem blockMean_mul_card (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) :
    S.blockMean z b * (S.rootFiber b).card = S.blockMass z b := by
  by_cases hb : (S.rootFiber b).card = 0
  · have hempty : S.rootFiber b = ∅ := Finset.card_eq_zero.mp hb
    simp [blockMean, blockMass, hempty]
  · exact div_mul_cancel₀ _ (by exact_mod_cast hb)

theorem sum_averageRoots_mul_sub [Fintype Modules] (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) : (∑ i, S.averageRoots z i * (z i - S.averageRoots z i)) = 0 := by
  rw [← S.sum_rootFiber]
  apply Finset.sum_eq_zero
  intro b _
  calc
    (∑ i ∈ S.rootFiber b, S.averageRoots z i * (z i - S.averageRoots z i)) =
        ∑ i ∈ S.rootFiber b, S.blockMean z b * (z i - S.blockMean z b) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [S.averageRoots_eq_of_mem z hi]
    _ = S.blockMean z b * (S.blockMass z b -
        S.blockMean z b * (S.rootFiber b).card) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [blockMass, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = 0 := by rw [S.blockMean_mul_card, sub_self, mul_zero]

/-- A full code coefficient increases for arbitrary real root weights.
The matching-square defect has no cross term after fibre averaging. -/
theorem codeCoefficient_le_averageRoots [Fintype Modules] (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (A : Kinds) :
    codeCoefficient S.codes z A ≤ codeCoefficient S.codes (S.averageRoots z) A := by
  have hp : ∀ p ∈ (S.codes.missing A).pairs,
      (∑ i ∈ p, z i) ^ 2 = (∑ i ∈ p, S.averageRoots z i) ^ 2 +
        (∑ i ∈ p, (z i - S.averageRoots z i)) ^ 2 +
        4 * ∑ i ∈ p, S.averageRoots z i * (z i - S.averageRoots z i) := by
    intro p hp
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ((S.codes.missing A).pair_card p hp)
    have havg := S.averageRoots_blockConstant z i j
      (S.missing_block A {i, j} hp i (by simp) j (by simp))
    simp [hij, havg]
    ring
  have hsum :
      (∑ p ∈ (S.codes.missing A).pairs, (∑ i ∈ p, z i) ^ 2) =
      (∑ p ∈ (S.codes.missing A).pairs, (∑ i ∈ p, S.averageRoots z i) ^ 2) +
      ∑ p ∈ (S.codes.missing A).pairs, (∑ i ∈ p, (z i - S.averageRoots z i)) ^ 2 := by
    simp_rw [Finset.sum_congr rfl hp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      (S.codes.missing A).sum_cover]
    simp only [S.sum_averageRoots_mul_sub, mul_zero, add_zero]
  rw [codeCoefficient_square_identity, codeCoefficient_square_identity,
    S.rootMass_averageRoots, hsum]
  have hnonneg : 0 ≤ ∑ p ∈ (S.codes.missing A).pairs,
      (∑ i ∈ p, (z i - S.averageRoots z i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem fiber_second_moment (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) :
    (∑ i ∈ S.rootFiber b, (z i) ^ 2) =
      rootVariance (S.rootFiber b) z + ∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 2 := by
  have h := second_moment_shift (S.rootFiber b) z (S.blockMean z b)
  have havg : (∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 2) =
      (S.rootFiber b).card * (S.blockMean z b) ^ 2 := by
    rw [Finset.sum_congr rfl (fun i hi => congrArg (· ^ 2) (S.averageRoots_eq_of_mem z hi))]
    simp
  rw [havg]
  change (∑ i ∈ S.rootFiber b, (z i) ^ 2) = rootVariance (S.rootFiber b) z +
    2 * S.blockMean z b * S.blockMass z b -
    (S.rootFiber b).card * (S.blockMean z b) ^ 2 at h
  rw [← S.blockMean_mul_card z b] at h
  nlinarith only [h]

private theorem fiber_average_variance (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) :
    rootVariance (S.rootFiber b) (S.averageRoots z) = 0 := by
  unfold rootVariance
  change (∑ i ∈ S.rootFiber b,
    (S.averageRoots z i - S.blockMass (S.averageRoots z) b / (S.rootFiber b).card) ^ 2) = 0
  rw [S.blockMass_averageRoots]
  apply Finset.sum_eq_zero
  intro i hi
  rw [S.averageRoots_eq_of_mem z hi]
  simp only [blockMean, sub_self, zero_pow (by omega : 2 ≠ 0)]

private theorem fiber_average_cubes (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) :
    centeredCubes (S.rootFiber b) (S.averageRoots z) = 0 := by
  unfold centeredCubes
  change (∑ i ∈ S.rootFiber b,
    (S.averageRoots z i - S.blockMass (S.averageRoots z) b / (S.rootFiber b).card) ^ 3) = 0
  rw [S.blockMass_averageRoots]
  apply Finset.sum_eq_zero
  intro i hi
  rw [S.averageRoots_eq_of_mem z hi]
  simp only [blockMean, sub_self, zero_pow (by omega : 3 ≠ 0)]

private theorem fiber_triples_average (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (b : Option Modules) (hb : 0 < (S.rootFiber b).card) :
    elementary (S.rootFiber b) (S.averageRoots z) 3 =
      coeffA (S.rootFiber b).card * (S.blockMass z b) ^ 3 := by
  rw [root_centered_identity _ _ hb, S.fiber_average_variance, S.fiber_average_cubes]
  change _ * (S.blockMass (S.averageRoots z) b) ^ 3 - _ * 0 + 0 / 3 = _
  rw [S.blockMass_averageRoots]
  ring

private theorem fiber_moment_bound (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) (b : Option Modules)
    (hb : (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    3 * rootMass z * (∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 2) -
        2 * (∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 3) +
        S.blockMass z b * rootVariance (S.rootFiber b) z / 2 ≤
      3 * rootMass z * (∑ i ∈ S.rootFiber b, (z i) ^ 2) -
        2 * (∑ i ∈ S.rootFiber b, (z i) ^ 3) := by
  by_cases hne : (S.rootFiber b).Nonempty
  · have h8 := hb hne
    have hbound := root_triples_variance_bound (S.rootFiber b) z h8 (fun i _ => hz i)
    have havg := S.fiber_triples_average z b (Finset.card_pos.mpr hne)
    change elementary (S.rootFiber b) z 3 ≤
      coeffA (S.rootFiber b).card * (S.blockMass z b) ^ 3 -
        S.blockMass z b / 12 * rootVariance (S.rootFiber b) z at hbound
    rw [← havg] at hbound
    have h₁ := elementary_third_identity (S.rootFiber b) z
    have h₂ := elementary_third_identity (S.rootFiber b) (S.averageRoots z)
    change 6 * elementary (S.rootFiber b) z 3 =
      (S.blockMass z b) ^ 3 - 3 * S.blockMass z b * (∑ i ∈ S.rootFiber b, (z i) ^ 2) +
        2 * (∑ i ∈ S.rootFiber b, (z i) ^ 3) at h₁
    change 6 * elementary (S.rootFiber b) (S.averageRoots z) 3 =
      (S.blockMass (S.averageRoots z) b) ^ 3 -
        3 * S.blockMass (S.averageRoots z) b *
          (∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 2) +
        2 * (∑ i ∈ S.rootFiber b, (S.averageRoots z i) ^ 3) at h₂
    rw [S.blockMass_averageRoots] at h₂
    have hsecond := S.fiber_second_moment z b
    have hV : 0 ≤ rootVariance (S.rootFiber b) z :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcross := mul_nonneg (sub_nonneg.mpr (S.blockMass_le_rootMass z hz b)) hV
    rw [hsecond] at h₁ ⊢
    nlinarith only [hbound, h₁, h₂, hcross]
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty, blockMass, rootVariance]

/-- The actual within-block variance gain in the complete root triple sum. -/
noncomputable def averagingDefect [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) : ℝ :=
  ∑ b : Option Modules, S.blockMass z b * rootVariance (S.rootFiber b) z / 12

theorem averagingDefect_nonneg [Fintype Modules] (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ S.averagingDefect z := by
  apply Finset.sum_nonneg
  intro b _
  exact div_nonneg (mul_nonneg (S.blockMass_nonneg z hz b)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)

/-- Averaging increases the genuine complete-root edge polynomial by a
positive-mass variance term. Empty root blocks impose no size condition. -/
theorem root_triples_le_averageRoots_defect [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    elementary Finset.univ z 3 + S.averagingDefect z ≤
      elementary Finset.univ (S.averageRoots z) 3 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => S.fiber_moment_bound z hz b (hsize b))
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div] at hsum
  rw [S.sum_rootFiber, S.sum_rootFiber, S.sum_rootFiber, S.sum_rootFiber] at hsum
  have h₁ := elementary_third_identity (Finset.univ : Finset Roots) z
  have h₂ := elementary_third_identity (Finset.univ : Finset Roots) (S.averageRoots z)
  change 6 * elementary Finset.univ z 3 = (rootMass z) ^ 3 -
    3 * rootMass z * (∑ i, (z i) ^ 2) + 2 * ∑ i, (z i) ^ 3 at h₁
  change 6 * elementary Finset.univ (S.averageRoots z) 3 =
    (rootMass (S.averageRoots z)) ^ 3 -
      3 * rootMass (S.averageRoots z) * (∑ i, (S.averageRoots z i) ^ 2) +
        2 * ∑ i, (S.averageRoots z i) ^ 3 at h₂
  rw [S.rootMass_averageRoots] at h₂
  unfold averagingDefect
  rw [← Finset.sum_div]
  linarith

theorem root_triples_le_averageRoots [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    elementary Finset.univ z 3 ≤ elementary Finset.univ (S.averageRoots z) 3 := by
  have h := S.root_triples_le_averageRoots_defect z hz hsize
  have hd := S.averagingDefect_nonneg z hz
  linarith

theorem averagingDefect_pos [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hnot : ¬ S.BlockConstant z) : 0 < S.averagingDefect z := by
  simp only [BlockConstant, not_forall] at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  let b := S.rootBlock i
  have hi : i ∈ S.rootFiber b := (S.mem_rootFiber _ _).mpr rfl
  have hj : j ∈ S.rootFiber b := (S.mem_rootFiber _ _).mpr hij.symm
  have hex : ∃ v ∈ S.rootFiber b, z v ≠ S.blockMean z b := by
    by_cases h : z i = S.blockMean z b
    · refine ⟨j, hj, ?_⟩
      intro h'
      exact hne (h.trans h'.symm)
    · exact ⟨i, hi, h⟩
  obtain ⟨v, hv, hvmean⟩ := hex
  have hV : 0 < rootVariance (S.rootFiber b) z := by
    have hpos : 0 < (z v - S.blockMean z b) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hvmean)
    apply hpos.trans_le
    exact Finset.single_le_sum (f := fun i => (z i - S.blockMean z b) ^ 2)
      (fun _ _ => sq_nonneg _) hv
  have hmass : 0 < S.blockMass z b := by
    by_contra h
    have hm : S.blockMass z b = 0 :=
      le_antisymm (le_of_not_gt h) (S.blockMass_nonneg z hz b)
    have hvle : z v ≤ S.blockMass z b :=
      Finset.single_le_sum (f := z) (fun i _ => hz i) hv
    have hzv : z v = 0 := le_antisymm (by simpa only [hm] using hvle) (hz v)
    exact hvmean (by simp [hzv, blockMean, hm])
  have hterm : 0 < S.blockMass z b * rootVariance (S.rootFiber b) z / 12 := by
    positivity
  apply hterm.trans_le
  unfold averagingDefect
  apply Finset.single_le_sum
    (f := fun c : Option Modules => S.blockMass z c * rootVariance (S.rootFiber c) z / 12)
    _ (Finset.mem_univ b)
  intro c _
  exact div_nonneg (mul_nonneg (S.blockMass_nonneg z hz c)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)

theorem root_triples_lt_averageRoots [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hnot : ¬ S.BlockConstant z) :
    elementary Finset.univ z 3 < elementary Finset.univ (S.averageRoots z) 3 := by
  have h := S.root_triples_le_averageRoots_defect z hz hsize
  have hd := S.averagingDefect_pos z hz hnot
  linarith

theorem phi_le_averageRoots [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (y : Kinds → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    S.phi z y ≤ S.phi (S.averageRoots z) y := by
  have hroot := S.root_triples_le_averageRoots z hz hsize
  have hcodes := Finset.sum_le_sum (s := Finset.univ) (fun A _ =>
    mul_le_mul_of_nonneg_right (S.codeCoefficient_le_averageRoots z A) (hy A))
  unfold phi
  rw [S.rootMass_averageRoots, S.correction_averageRoots]
  linarith

theorem phi_lt_averageRoots [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (y : Kinds → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hnot : ¬ S.BlockConstant z) : S.phi z y < S.phi (S.averageRoots z) y := by
  have hroot := S.root_triples_lt_averageRoots z hz hsize hnot
  have hcodes := Finset.sum_le_sum (s := Finset.univ) (fun A _ =>
    mul_le_mul_of_nonneg_right (S.codeCoefficient_le_averageRoots z A) (hy A))
  unfold phi
  rw [S.rootMass_averageRoots, S.correction_averageRoots]
  linarith

/-- Any maximum, even when only the root weights with fixed total mass
are allowed to vary, must be constant on every actual root block. -/
theorem blockConstant_of_phi_maximizer [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (z : Roots → ℝ) (y : Kinds → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hy : ∀ A, 0 ≤ y A)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : ∀ z' : Roots → ℝ, (∀ i, 0 ≤ z' i) → rootMass z' = rootMass z →
      S.phi z' y ≤ S.phi z y) : S.BlockConstant z := by
  by_contra hnot
  exact (not_lt_of_ge (hmax (S.averageRoots z) (S.averageRoots_nonneg z hz)
    (S.rootMass_averageRoots z))) (S.phi_lt_averageRoots z y hz hy hsize hnot)

/-- The actual macro polynomial on the joint root/type simplex. -/
noncomputable def jointPhi [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (p : Roots ⊕ Kinds → ℝ) : ℝ :=
  S.phi (fun i => p (.inl i)) (fun A => p (.inr A))

theorem continuous_jointPhi [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) : Continuous S.jointPhi := by
  unfold jointPhi phi correction moduleWeight ModuleData.correction codeCoefficient rootMass elementary
  fun_prop

/-- A genuine maximum exists on the nonnegative simplex of all root and
type weights. No localization or curvature assumption is needed. -/
theorem exists_phi_maximizer [Fintype Kinds] [Fintype Modules]
    [Nonempty (Roots ⊕ Kinds)] (S : ScalarData Roots Kinds Modules) :
    ∃ p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧
      ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' → S.jointPhi p' ≤ S.jointPhi p := by
  obtain ⟨p, hp, hmax⟩ := (probabilityWeights_isCompact (V := Roots ⊕ Kinds)).exists_isMaxOn
    probabilityWeights_nonempty S.continuous_jointPhi.continuousOn
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

theorem blockConstant_of_jointPhi_maximizer [Fintype Kinds] [Fintype Modules]
    (S : ScalarData Roots Kinds Modules) (p : Roots ⊕ Kinds → ℝ)
    (hp : ProbabilityWeights p)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hmax : ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' → S.jointPhi p' ≤ S.jointPhi p) :
    S.BlockConstant (fun i => p (.inl i)) := by
  apply S.blockConstant_of_phi_maximizer (fun i => p (.inl i)) (fun A => p (.inr A))
    (fun i => hp.1 _) (fun A => hp.1 _) hsize
  intro z' hz' hmass
  have hp' : ProbabilityWeights (Sum.elim z' (fun A => p (.inr A))) := by
    constructor
    · intro a
      cases a with
      | inl i => exact hz' i
      | inr A => exact hp.1 _
    · have hsum := hp.2
      rw [Fintype.sum_sum_type]
      change rootMass z' + typeMass (fun A => p (.inr A)) = 1
      rw [hmass]
      simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hsum
  exact hmax _ hp'

theorem exists_blockConstant_phi_maximizer [Fintype Kinds] [Fintype Modules]
    [Nonempty (Roots ⊕ Kinds)] (S : ScalarData Roots Kinds Modules)
    (hsize : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    ∃ p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧
      S.BlockConstant (fun i => p (.inl i)) ∧
      ∀ p' : Roots ⊕ Kinds → ℝ, ProbabilityWeights p' → S.jointPhi p' ≤ S.jointPhi p := by
  obtain ⟨p, hp, hmax⟩ := S.exists_phi_maximizer
  exact ⟨p, hp, S.blockConstant_of_jointPhi_maximizer p hp hsize hmax, hmax⟩

end ScalarData

end TuranUniversality.StructuralThree
