module

public import TuranUniversality.StructuralThree.ActualShadowKernel

@[expose] public section

/-! # Actual failures of transitivity in the zero shadow relation

The weights count literal pairs and triples in the unchanged graph.
A positive common lower bound on the root weights converts the actual
kernel obstruction into the uncolored shadow obstruction.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ActualShadowTriples

open scoped BigOperators Classical
open ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [DecidableEq Roots] [DecidableEq Data]

theorem kernel_ge_floor (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (δ : ℝ) (hδ : ∀ r, δ ≤ z r)
    (a b : Data) (hab : RootShadow.Adjacent H a b) : δ ≤ kernel H z a b := by
  obtain ⟨r,hr⟩ := hab
  have hterm : z r = if {Sum.inl r,Sum.inr a,Sum.inr b} ∈ H.edges then z r else 0 := by simp [hr]
  calc
    δ ≤ z r := hδ r
    _ = if {Sum.inl r,Sum.inr a,Sum.inr b} ∈ H.edges then z r else 0 := hterm
    _ ≤ kernel H z a b := by
      unfold kernel
      exact Finset.single_le_sum (f := fun s : Roots =>
        if {Sum.inl s,Sum.inr a,Sum.inr b} ∈ H.edges then z s else 0)
        (fun s _ => by split_ifs <;> first | exact hz s | rfl) (Finset.mem_univ r)

def nontransitiveMass (H : RGraph (Roots ⊕ Data) 3) (E : Finset Data) (x : Data → ℝ) : ℝ :=
  ∑ b : ↥E, ∑ a : ↥E, ∑ c : ↥E,
    if ¬ RootShadow.Adjacent H b.val a.val ∧ ¬ RootShadow.Adjacent H b.val c.val ∧
        RootShadow.Adjacent H a.val c.val then x b.val * x a.val * x c.val else 0

def weightedZeroTriples (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (E : Finset Data) (x : Data → ℝ) : ℝ :=
  ∑ b : ↥E, ∑ a : ↥E, ∑ c : ↥E,
    if ¬ RootShadow.Adjacent H b.val a.val ∧ ¬ RootShadow.Adjacent H b.val c.val then
      kernel H z a.val c.val * x b.val * x a.val * x c.val else 0

omit [Fintype Roots] in
theorem nontransitiveMass_nonneg (H : RGraph (Roots ⊕ Data) 3) (E : Finset Data)
    (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) : 0 ≤ nontransitiveMass H E x := by
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact mul_nonneg (mul_nonneg (hx _) (hx _)) (hx _)
  · rfl

theorem weightedZeroTriples_nonneg (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (E : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    0 ≤ weightedZeroTriples H z E x := by
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (kernel_nonneg H z hz _ _) (hx _)) (hx _)) (hx _)
  · rfl

theorem weightedZeroTriples_eq_kernel (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 < z r) (E : Finset Data) (x : Data → ℝ) :
    weightedZeroTriples H z E x =
      ∑ b : ↥E, ∑ a : ↥E, ∑ c : ↥E,
        if kernel H z b.val a.val = 0 ∧ kernel H z b.val c.val = 0 then
          kernel H z a.val c.val * x b.val * x a.val * x c.val else 0 := by
  simp only [weightedZeroTriples,kernel_zero_iff H z hz]

theorem floor_mul_nontransitiveMass_le (H : RGraph (Roots ⊕ Data) 3) (z : Roots → ℝ)
    (hz : ∀ r, 0 ≤ z r) (δ : ℝ) (hδ : ∀ r, δ ≤ z r)
    (E : Finset Data) (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) :
    δ * nontransitiveMass H E x ≤ weightedZeroTriples H z E x := by
  unfold nontransitiveMass weightedZeroTriples
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro c _
  by_cases hba : ¬ RootShadow.Adjacent H b.val a.val
  · by_cases hbc : ¬ RootShadow.Adjacent H b.val c.val
    · by_cases hac : RootShadow.Adjacent H a.val c.val
      · have hw := mul_nonneg (mul_nonneg (hx b.val) (hx a.val)) (hx c.val)
        have h := mul_le_mul_of_nonneg_right (kernel_ge_floor H z hz δ hδ a.val c.val hac) hw
        simpa [hba,hbc,hac,mul_assoc] using h
      · simpa [hba,hbc,hac] using
          mul_nonneg (mul_nonneg (mul_nonneg (kernel_nonneg H z hz a.val c.val)
            (hx b.val)) (hx a.val)) (hx c.val)
    · simp [hba,hbc]
  · simp [hba]

end TuranUniversality.StructuralThree.ActualShadowTriples
