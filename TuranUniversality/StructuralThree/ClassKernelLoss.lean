module

public import TuranUniversality.StructuralThree.ClassSamplingOuterEdit
public import TuranUniversality.Hypergraph.FiniteProfiles

@[expose] public section

/-! # Class collision loss for a fixed original role template -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassKernelLoss

open scoped BigOperators Classical
open ClassRepresentativeSampling IndependentVectorSampling ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V Label : Type*} [Fintype V] [DecidableEq V] [DecidableEq Label]

omit [DecidableEq V] in
theorem within_le_of_small_classes (c : V → Label) (K : V → V → ℝ)
    (x : V → ℝ) (hx : ∀ a,0 ≤ x a) (hm : (∑ a,x a) ≤ 1)
    (M : Finset Label) (ω : ℝ) (hω : 0 ≤ ω)
    (hK : ∀ a b,K a b ≤ 1)
    (hzero : ∀ a b,c a = c b → c a ∈ M → K a b = 0)
    (hsmall : ∀ j,j ∉ M → mass (cell c x j) ≤ ω) :
    withinQuadratic c K x ≤ ω/2 := by
  have hrow (a : V) : (∑ b,if c a = c b then x a*K a b*x b else 0) ≤ x a*ω := by
    by_cases ha : c a ∈ M
    · have hz : (∑ b,if c a = c b then x a*K a b*x b else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        by_cases hab : c a = c b
        · simp only [ite_eq_left hab,hzero a b hab ha,mul_zero,zero_mul]
        · exact ite_eq_right hab
      rw [hz]
      exact mul_nonneg (hx a) hω
    · calc
        _ ≤ ∑ b,x a * cell c x (c a) b := by
          apply Finset.sum_le_sum
          intro b _
          by_cases hab : c a = c b
          · simp only [ite_eq_left hab,cell,ite_eq_left hab.symm]
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK a b) (hx a)) (hx b)
            simpa only [mul_one] using h
          · simp only [ite_eq_right hab,cell,ite_eq_right (Ne.symm hab),mul_zero,le_refl]
        _ = x a * mass (cell c x (c a)) := (Finset.mul_sum _ _ _).symm
        _ ≤ x a*ω := mul_le_mul_of_nonneg_left (hsmall (c a) ha) (hx a)
  have hs := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset V)) => hrow a)
  rw [← Finset.sum_mul] at hs
  have hm' := mul_le_mul_of_nonneg_right hm hω
  unfold withinQuadratic
  nlinarith

variable {Roots Roles : Type*} [Fintype Roots] [DecidableEq Roots]
  [DecidableEq Roles]

theorem kernel_zero_of_role_count (P : FiniteRolePattern Roles 3)
    (ρ : Roots ⊕ V → Roles) (z : Roots → ℝ) (a b : V)
    (hab : ρ (.inr a) = ρ (.inr b))
    (hcount : ∀ m ∈ P.edges,m.count (ρ (.inr a)) ≤ 1) :
    kernel (P.graph ρ) z a b = 0 := by
  by_cases he : a = b
  · subst b
    exact kernel_diag _ _ _
  · unfold kernel
    apply Finset.sum_eq_zero
    intro r _
    have hn : {Sum.inl r,Sum.inr a,Sum.inr b} ∉ (P.graph ρ).edges := by
      intro hm
      have hp := (FiniteRolePattern.mem_graph P ρ _).mp hm
      have hc := hcount _ hp.2
      have hs : ({Sum.inr a,Sum.inr b} : Finset (Roots ⊕ V)) ⊆
          ({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ V)).filter (fun v => ρ (.inr a) = ρ v) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with h | h
        · subst v
          simp
        · have hv' := Finset.mem_singleton.mp h
          subst v
          simp [hab]
      have hn := Finset.card_le_card hs
      rw [Finset.card_pair (fun h => he (Sum.inr.inj h))] at hn
      rw [Multiset.count_map,← Finset.filter_val] at hc
      change (({Sum.inl r,Sum.inr a,Sum.inr b} : Finset (Roots ⊕ V)).filter
        (fun v => ρ (.inr a) = ρ v)).card ≤ 1 at hc
      omega
    exact ite_eq_right hn

end TuranUniversality.StructuralThree.ClassKernelLoss
