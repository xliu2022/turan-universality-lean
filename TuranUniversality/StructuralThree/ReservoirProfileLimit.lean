module

public import TuranUniversality.StructuralThree.ReservoirRolePattern
public import TuranUniversality.StructuralThree.GuardedFiberWeights
public import TuranUniversality.StructuralThree.MacroMaximum
public import TuranUniversality.Structural.ExtremalProfiles

@[expose] public section

/-! # All coordinates of the actual finite reservoirs converge to the pattern -/

namespace TuranUniversality.StructuralThree.ReservoirRolePattern

open Density Weighted Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

noncomputable def productWeights (n : ℕ) (z : Roots ⊕ Kinds → ℝ) :
    (Roots ⊕ Kinds) × Fin n → ℝ := fun a => z a.1 / n

noncomputable def finiteWeights (n : ℕ) (z : Roots ⊕ Kinds → ℝ) :
    Roots ⊕ (Kinds × Fin n) → ℝ :=
  Sum.elim (fun r => z (.inl r)) (FiniteReservoirModel.weights n (fun k => z (.inr k)))

omit [DecidableEq Roots] [DecidableEq Kinds] in
theorem product_probability (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ)
    (hz : ProbabilityWeights z) : ProbabilityWeights (productWeights n z) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  refine ⟨fun a => div_nonneg (hz.1 a.1) (Nat.cast_nonneg n),?_⟩
  simp only [productWeights,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = ∑ r, z r := Finset.sum_congr rfl (fun r _ => by field_simp)
    _ = 1 := hz.2

theorem pushforward_first (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ) :
    pushforwardWeight Prod.fst (productWeights n z) = z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  funext r
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type]
  simp [productWeights]
  field_simp

theorem pushforward_collapse (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ) :
    pushforwardWeight (fun a : (Roots ⊕ Kinds) × Fin n => realize a.1 a.2)
      (productWeights n z) = finiteWeights n z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  funext v
  rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type,Fintype.sum_sum_type]
  cases v with
  | inl r =>
    simp [realize,productWeights,finiteWeights]
    field_simp
  | inr v =>
    rcases v with ⟨k,i⟩
    simp [realize,productWeights,finiteWeights,FiniteReservoirModel.weights,ite_and]

theorem finite_profile_eq (S : ScalarData Roots Kinds Modules)
    (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ) :
    SetFamily.weightedProfile ((pattern S).graph
      (Prod.fst : (Roots ⊕ Kinds) × Fin n → Roots ⊕ Kinds)) (productWeights n z) =
      SetFamily.weightedProfile (FiniteReservoirModel.graph S n) (finiteWeights n z) := by
  rw [← graph_eq_pattern S Prod.fst Prod.snd (fun _ _ h => h)]
  funext H
  change H.2.weightedHomDensity _ _ = _
  rw [RGraph.weightedHomDensity_inverseImage,pushforward_collapse n hn z]
  rfl

theorem finite_probability (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ)
    (hz : ProbabilityWeights z) : ProbabilityWeights (finiteWeights n z) := by
  rw [← pushforward_collapse n hn z]
  exact pushforwardWeight_probability _ _ (product_probability n hn z hz)

omit [DecidableEq Roots] [DecidableEq Kinds] in
theorem product_square_sum (n : ℕ) (hn : 0 < n) (z : Roots ⊕ Kinds → ℝ) :
    (∑ a, (productWeights n z a)^2) = (∑ r, (z r)^2)/n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  simp only [productWeights,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  field_simp

theorem profile_tendsto (S : ScalarData Roots Kinds Modules)
    (z : Roots ⊕ Kinds → ℝ) (hz : ProbabilityWeights z) :
    Tendsto (fun n => SetFamily.weightedProfile (FiniteReservoirModel.graph S (n+1))
      (finiteWeights (n+1) z)) atTop (𝓝 ((pattern S).profile z)) := by
  have hs : Tendsto (fun n => ∑ a, (productWeights (n+1) z a)^2) atTop (𝓝 0) := by
    simp_rw [product_square_sum _ (Nat.succ_pos _) z]
    exact (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat _)
  have hm : Tendsto (fun n => pushforwardWeight Prod.fst (productWeights (n+1) z))
      atTop (𝓝 z) := by
    simp_rw [pushforward_first _ (Nat.succ_pos _) z]
    exact tendsto_const_nhds
  have ht := (pattern S).weightedProfile_tendsto (fun _ => Prod.fst)
    (fun n => productWeights (n+1) z) (fun n => product_probability _ (Nat.succ_pos _) z hz)
    atTop z hm hs
  change Tendsto (fun n => SetFamily.weightedProfile ((pattern S).graph Prod.fst)
    (productWeights (n+1) z)) atTop (𝓝 ((pattern S).profile z)) at ht
  simpa only [finite_profile_eq S _ (Nat.succ_pos _) z] using ht

theorem edge_coordinate (S : ScalarData Roots Kinds Modules)
    (z : Roots ⊕ Kinds → ℝ) (hz : ProbabilityWeights z) :
    (pattern S).profile z (SetFamily.edgeTest 3) = 6*S.jointPhi z := by
  have ht := (tendsto_pi_nhds.mp (profile_tendsto S z hz)) (SetFamily.edgeTest 3)
  have he := (FiniteReservoirModel.score_tendsto S (fun r => z (.inl r))
    (fun k => z (.inr k))).const_mul 6
  apply tendsto_nhds_unique ht
  simpa only [SetFamily.weightedProfile,SetFamily.edgeTest,RGraph.weightedHomDensity_oneEdge,
    finiteWeights,ScalarData.jointPhi,
    show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] using he

end TuranUniversality.StructuralThree.ReservoirRolePattern
