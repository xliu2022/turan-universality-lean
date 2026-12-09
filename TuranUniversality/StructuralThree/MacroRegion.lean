module

public import TuranUniversality.StructuralThree.MacroWindow
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-!
# The actual open convex macro region

The affine domain imposes total mass one and equality on actual root blocks.
The strict coordinate box is open in the finite product topology and convex.
Their intersection is convex and is an open neighborhood relative to the
affine domain at each of its points.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators Topology
open Weighted Set

universe u v w

namespace MacroRegion

def openBox {Roots : Type u} {Kinds : Type v} (q : ℝ) : Set (Roots ⊕ Kinds → ℝ) :=
  {p | (∀ i, 0 < p (.inl i) ∧ p (.inl i) < 2 / q) ∧
    ∀ A, 0 < p (.inr A) ∧ p (.inr A) < 1 / q}

theorem convex_openBox {Roots : Type u} {Kinds : Type v} (q : ℝ) :
    Convex ℝ (openBox (Roots := Roots) (Kinds := Kinds) q) := by
  intro p hp p' hp' a b ha hb hab
  constructor
  · intro i
    exact (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (2 / q)) (hp.1 i) (hp'.1 i) ha hb hab
  · intro A
    exact (convex_Ioo (𝕜 := ℝ) (0 : ℝ) (1 / q)) (hp.2 A) (hp'.2 A) ha hb hab

theorem isOpen_openBox {Roots : Type u} {Kinds : Type v}
    [Fintype Roots] [Fintype Kinds] (q : ℝ) :
    IsOpen (openBox (Roots := Roots) (Kinds := Kinds) q) := by
  have heq : openBox (Roots := Roots) (Kinds := Kinds) q =
      (⋂ i : Roots, {p : Roots ⊕ Kinds → ℝ | p (.inl i) ∈ Ioo 0 (2 / q)}) ∩
      (⋂ A : Kinds, {p : Roots ⊕ Kinds → ℝ | p (.inr A) ∈ Ioo 0 (1 / q)}) := by
    ext p
    simp only [openBox, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ioo]
  rw [heq]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (continuous_apply (Sum.inl i : Roots ⊕ Kinds))
  · exact isOpen_iInter_of_finite fun A =>
      isOpen_Ioo.preimage (continuous_apply (Sum.inr A : Roots ⊕ Kinds))

/-- The previously proved strict margins lie inside the open coordinate box. -/
theorem mem_openBox_of_strict_margins {Roots : Type u} {Kinds : Type v}
    (q : ℝ) (p : Roots ⊕ Kinds → ℝ) (hq : 0 < q)
    (hz : ∀ i, 15 / (16 * q) < p (.inl i) ∧ p (.inl i) < 17 / (16 * q))
    (hy : ∀ A, 7 / (16 * q) < p (.inr A) ∧ p (.inr A) < 9 / (16 * q)) :
    p ∈ openBox q := by
  have hroot : 17 / (16 * q) ≤ 2 / q := by
    apply (div_le_div_iff₀ (show 0 < 16 * q by positivity) hq).mpr
    nlinarith only [hq]
  have htype : 9 / (16 * q) ≤ 1 / q := by
    apply (div_le_div_iff₀ (show 0 < 16 * q by positivity) hq).mpr
    nlinarith only [hq]
  constructor
  · intro i
    exact ⟨(show 0 ≤ 15 / (16 * q) by positivity).trans_lt (hz i).1, (hz i).2.trans_le hroot⟩
  · intro A
    exact ⟨(show 0 ≤ 7 / (16 * q) by positivity).trans_lt (hy A).1, (hy A).2.trans_le htype⟩

theorem inBox_of_mem_openBox {Roots : Type u} {Kinds : Type v}
    (q : ℝ) (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ openBox q) :
    MacroWindow.InBox q (fun i => p (.inl i)) (fun A => p (.inr A)) :=
  ⟨fun i => ⟨(hp.1 i).1.le, (hp.1 i).2.le⟩,
    fun A => ⟨(hp.2 A).1.le, (hp.2 A).2.le⟩⟩

theorem positive_of_mem_openBox {Roots : Type u} {Kinds : Type v}
    (q : ℝ) (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ openBox q) : ∀ a, 0 < p a := by
  intro a
  cases a with
  | inl i => exact (hp.1 i).1
  | inr A => exact (hp.2 A).1

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]

def affineDomain (S : ScalarData Roots Kinds Modules) : Set (Roots ⊕ Kinds → ℝ) :=
  {p | (∑ a, p a) = 1 ∧ S.BlockConstant (fun i => p (.inl i))}

def region (S : ScalarData Roots Kinds Modules) (q : ℝ) : Set (Roots ⊕ Kinds → ℝ) :=
  affineDomain S ∩ openBox q

theorem convex_affineDomain (S : ScalarData Roots Kinds Modules) : Convex ℝ (affineDomain S) := by
  intro p hp p' hp' a b _ _ hab
  constructor
  · change Finset.univ.sum (fun i : Roots ⊕ Kinds => a * p i + b * p' i) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp.1, hp'.1, mul_one]
    exact hab
  · intro i j hij
    change a * p (.inl i) + b * p' (.inl i) = a * p (.inl j) + b * p' (.inl j)
    have h₀ : p (.inl i) = p (.inl j) := hp.2 i j hij
    have h₁ : p' (.inl i) = p' (.inl j) := hp'.2 i j hij
    rw [h₀, h₁]

theorem convex_region (S : ScalarData Roots Kinds Modules) (q : ℝ) : Convex ℝ (region S q) :=
  (convex_affineDomain S).inter (convex_openBox q)

/-- The region is open in the subspace topology of the actual affine domain. -/
theorem isOpen_region_subtype (S : ScalarData Roots Kinds Modules) (q : ℝ) :
    IsOpen {p : affineDomain S | (p : Roots ⊕ Kinds → ℝ) ∈ region S q} := by
  have heq : {p : affineDomain S | (p : Roots ⊕ Kinds → ℝ) ∈ region S q} =
      (Subtype.val : affineDomain S → (Roots ⊕ Kinds → ℝ)) ⁻¹' openBox q := by
    ext p
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨p.property, h⟩
  rw [heq]
  exact (isOpen_openBox q).preimage continuous_subtype_val

theorem region_mem_nhdsWithin (S : ScalarData Roots Kinds Modules) (q : ℝ)
    (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ region S q) : region S q ∈ 𝓝[affineDomain S] p :=
  inter_mem_nhdsWithin _ ((isOpen_openBox q).mem_nhds hp.2)

theorem probabilityWeights_of_mem_region (S : ScalarData Roots Kinds Modules) (q : ℝ)
    (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ region S q) : ProbabilityWeights p :=
  ⟨fun a => (positive_of_mem_openBox q p hp.2 a).le, hp.1.1⟩

theorem inBox_of_mem_region (S : ScalarData Roots Kinds Modules) (q : ℝ)
    (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ region S q) :
    MacroWindow.InBox q (fun i => p (.inl i)) (fun A => p (.inr A)) :=
  inBox_of_mem_openBox q p hp.2

theorem mass_of_mem_affineDomain (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (hp : p ∈ affineDomain S) :
    rootMass (fun i => p (.inl i)) + typeMass (fun A => p (.inr A)) = 1 := by
  simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hp.1

end MacroRegion

namespace ScalarData

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- A probability point whose zero-ambiguous-mass capped score lies in the
proved near-maximum strip belongs to the actual open box. -/
theorem mem_openBox_of_near_maximum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (Q ε P : ℝ) (L : ℕ)
    (hp : ProbabilityWeights p) (hQ : 0 ≤ Q)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hP : P ≤ S.cappedScore (fun r => p (.inl r)) (fun A => p (.inr A)) 0 Q ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P)
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    p ∈ MacroRegion.openBox (Fintype.card Roots : ℝ) := by
  have hmC : Fintype.card Kinds ≤
      referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L := by
    unfold referenceErrorConstant
    omega
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    exact_mod_cast (show 0 < Fintype.card Roots by omega)
  have hmass : rootMass (fun r => p (.inl r)) + (typeMass (fun A => p (.inr A)) + 0) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type, add_zero] using hp.2
  obtain ⟨hz, hy⟩ := S.pointwise_strict_margins_near_maximum
    (fun r => p (.inl r)) (fun A => p (.inr A)) 0 Q ε P L
    hm (fun r => hp.1 _) (fun A => hp.1 _) (by norm_num) hQ hmass hε hεm
    hL hlarge hsize hquartic hP hnear hrootSize htypeSize
  exact MacroRegion.mem_openBox_of_strict_margins (Fintype.card Roots : ℝ) p hqpos hz hy

/-- On the actual block-constant affine domain, the same score comparison
places the point in the relatively open convex region. -/
theorem mem_region_of_near_maximum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (Q ε P : ℝ) (L : ℕ)
    (hp : ProbabilityWeights p) (hblock : S.BlockConstant (fun r => p (.inl r))) (hQ : 0 ≤ Q)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hP : P ≤ S.cappedScore (fun r => p (.inl r)) (fun A => p (.inr A)) 0 Q ε)
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ P)
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ)) :
    p ∈ MacroRegion.region S (Fintype.card Roots : ℝ) := by
  refine ⟨⟨hp.2, hblock⟩, ?_⟩
  exact S.mem_openBox_of_near_maximum p Q ε P L hp hQ hm hε hεm hL
    hlarge hsize hquartic hP hnear hrootSize htypeSize

end ScalarData

end TuranUniversality.StructuralThree
