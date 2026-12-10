module

public import TuranUniversality.StructuralThree.CompletedConvergence

/-! # A uniform score gap away from a unique completed optimizer -/

@[expose] public section

namespace TuranUniversality.StructuralThree.CompletedProfile

open scoped BigOperators Topology

universe u v w a b
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type a} {Components : Type b}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

theorem exists_score_gap_for_dist
    (P : SaturatedPresentation S Data Components) (o : Data) (κ : ℝ)
    (pstar : Coord Roots Data Kinds → ℝ)
    (hmax : ∀ p, ProbabilityWeights p → score P o κ p ≤ score P o κ pstar)
    (hunique : ∀ p, ProbabilityWeights p →
      (∀ q, ProbabilityWeights q → score P o κ q ≤ score P o κ p) → p = pstar)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, ProbabilityWeights p →
      score P o κ pstar - δ ≤ score P o κ p → dist p pstar < ε := by
  let bad : Set (Coord Roots Data Kinds → ℝ) :=
    {p | ProbabilityWeights p ∧ ε ≤ dist p pstar}
  have hc : IsCompact bad := probabilityWeights_isCompact.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hn : bad.Nonempty
  · obtain ⟨q, hq, hqmax⟩ := hc.exists_isMaxOn hn (continuous_score P o κ).continuousOn
    have hlt : score P o κ q < score P o κ pstar := by
      apply lt_of_le_of_ne (hmax q hq.1)
      intro heq
      have hp := hunique q hq.1 (fun r hr => (hmax r hr).trans_eq heq.symm)
      have hd := hq.2
      rw [hp, dist_self] at hd
      exact (not_le_of_gt hε) hd
    refine ⟨(score P o κ pstar - score P o κ q) / 2, half_pos (sub_pos.mpr hlt), ?_⟩
    intro p hp hnear
    by_contra hd
    have hm := hqmax (show p ∈ bad from ⟨hp, le_of_not_gt hd⟩)
    change score P o κ p ≤ score P o κ q at hm
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro p hp _
    by_contra hd
    exact hn ⟨p, hp, le_of_not_gt hd⟩

end TuranUniversality.StructuralThree.CompletedProfile
