module

public import TuranUniversality.StructuralThree.MacroUniqueness

@[expose] public section

/-! # A quantitative distance bound from the actual macro score gap

The midpoint gain controls the squared distance to any maximizing point by
the lost macro score. Fine localization places high-score points and the
actual maximizer in the box where the gain has been proved.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules] [Nonempty (Roots ⊕ Kinds)]

/-- Inside the curvature box, the squared root/type distance to an actual
maximizer is at most eight times the macro score loss. -/
theorem distance_sq_le_gap_of_inBox (S : ScalarData Roots Kinds Modules)
    (p pstar : Roots ⊕ Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hp : ProbabilityWeights p) (hstar : ProbabilityWeights pstar)
    (hmax : S.jointPhi pstar = S.macroMaximum)
    (hz : S.BlockConstant (fun r => p (.inl r)))
    (hzstar : S.BlockConstant (fun r => pstar (.inl r)))
    (hb : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => p (.inl r)) (fun A => p (.inr A)))
    (hbstar : MacroWindow.InBox (Fintype.card Roots : ℝ)
      (fun r => pstar (.inl r)) (fun A => pstar (.inr A)))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    (∑ r, (pstar (.inl r) - p (.inl r)) ^ 2) +
      (∑ A, (pstar (.inr A) - p (.inr A)) ^ 2) ≤
      8 * (S.macroMaximum - S.jointPhi p) := by
  have hm : rootMass (fun r => p (.inl r)) + typeMass (fun A => p (.inr A)) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hp.2
  have hmstar : rootMass (fun r => pstar (.inl r)) + typeMass (fun A => pstar (.inr A)) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type] using hstar.2
  have hg := S.phi_midpoint_gain (fun r => p (.inl r)) (fun r => pstar (.inl r))
    (fun A => p (.inr A)) (fun A => pstar (.inr A)) L hq hz hzstar hm hmstar hb hbstar
    hL hbase hcorr
  have hu := S.jointPhi_le_macroMaximum (MacroPolarization.midpoint p pstar)
    (MacroWindow.probability_midpoint p pstar hp hstar)
  change (S.jointPhi p + S.jointPhi pstar) / 2 +
    ((∑ A, (pstar (.inr A) - p (.inr A)) ^ 2) +
      ∑ r, (pstar (.inl r) - p (.inl r)) ^ 2) / 16 ≤
    S.jointPhi (MacroPolarization.midpoint p pstar) at hg
  linarith only [hg, hu, hmax]

/-- A high-score block-constant probability point lies close to the actual
maximizer, with the exact score gap retained in the conclusion. -/
theorem distance_sq_le_gap_near_maximum (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (ε : ℝ) (L : ℕ)
    (hp : ProbabilityWeights p) (hz : S.BlockConstant (fun r => p (.inl r)))
    (hnear : S.macroMaximum - 1 / (Fintype.card Roots : ℝ) ^ 3 ≤ S.jointPhi p)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε) (hεupper : ε ≤ 1 / 6)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    (∑ r, (S.maximumWeights (.inl r) - p (.inl r)) ^ 2) +
      (∑ A, (S.maximumWeights (.inr A) - p (.inr A)) ^ 2) ≤
      8 * (S.macroMaximum - S.jointPhi p) := by
  have hqpos : (0 : ℝ) < Fintype.card Roots := by
    have hmpos : (0 : ℝ) ≤ Fintype.card Kinds := Nat.cast_nonneg _
    linarith
  have hq : 0 < Fintype.card Roots := by exact_mod_cast hqpos
  have hmass : rootMass (fun r => p (.inl r)) +
      (typeMass (fun A => p (.inr A)) + 0) = 1 := by
    simpa only [rootMass, typeMass, Fintype.sum_sum_type, add_zero] using hp.2
  have hmargins := S.pointwise_strict_margins_near_maximum
    (fun r => p (.inl r)) (fun A => p (.inr A)) 0 0 ε (S.jointPhi p) L
    hm (fun r => hp.1 _) (fun A => hp.1 _) (by norm_num) (by norm_num) hmass
    hε hεm hL hlarge hsize hquartic
    (S.phi_le_cappedScore_zero _ _ ε (fun A => hp.1 _) hεupper)
    hnear hrootSize htypeSize
  exact S.distance_sq_le_gap_of_inBox p S.maximumWeights L hq hp S.maximumWeights_probability rfl
    hz (S.blockConstant_of_eq_macroMaximum S.maximumWeights S.maximumWeights_probability rfl hblocks)
    (MacroWindow.of_strict_margins (Fintype.card Roots : ℝ) _ _ hqpos hmargins.1 hmargins.2)
    (S.maximizer_inBox S.maximumWeights ε L S.maximumWeights_probability rfl hm hε hεupper hεm
      hL hlarge hsize hquartic hrootSize htypeSize)
    hL hbase hcorr

end TuranUniversality.StructuralThree.ScalarData
