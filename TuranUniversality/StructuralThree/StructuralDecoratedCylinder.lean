module

public import TuranUniversality.StructuralThree.StructuralActualScore
public import TuranUniversality.StructuralThree.StructuralLegalCylinder
public import TuranUniversality.StructuralThree.RootedDataRestriction

@[expose] public section

/-! # The decorated outer score forces an actual legal cylinder

The score is the literal outer edge polynomial plus the normalized inner
coefficient times the cube of its pooled location's mass. The inner graph
is not made into a pair-covered data carrier. This is the score produced
by protected endpoint reduction, and it avoids imposing incompatible
coverage and endpoint-independence conditions on the original inner graph.
-/

namespace TuranUniversality.StructuralThree.StructuralDecoratedCylinder

open scoped BigOperators
open Weighted StructuralPhysicalTypes RootedGraphSplit DecodedMatchingExtraction
  StructuralActualScore StructuralPhysicalDefect StructuralCausalCylinder StructuralLegalCylinder

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)

noncomputable def score (G : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (p : Data) : ℝ :=
  G.edgePolynomial (Sum.elim z x) + κ * (x p)^3

variable (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
  (hG : RootedGraphPatterns.Free (StructuralLocalCompiler.rootedFamily terminal initial seed P E block) G)
  (hcover : Covered (outer G) (Finset.univ : Finset Data))
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates E (outer G) a = {kind a})

include houter hG hcover hdecl in
theorem outer_score_le_macro (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    G.edgePolynomial (Sum.elim z x) ≤
      rawMacro terminal initial seed E block z ((typePartition kind).mass x) := by
  have h := StructuralActualScore.edgePolynomial_le terminal initial seed P E block G hG
    hcover kind hdecl z x hz hx
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty G |>.mp houter] at h
  simp only [Finset.sum_empty, add_zero] at h
  have hpen : 0 ≤ weightedPenalty terminal initial seed P E block G hG Finset.univ hcover
      (blockMass block z) x := by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun e _ => mul_nonneg
      (Finset.sum_nonneg fun r _ => hz r)
      (moduleDefect_nonneg terminal initial seed P E block G hG Finset.univ hcover x e)
  linarith

include houter hdecl in
theorem score_le (z : Roots → ℝ) (x : Data → ℝ) (κ : ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    score G z x κ p ≤
      rawMacro terminal initial seed E block z ((typePartition kind).mass x) -
      weightedPenalty terminal initial seed P E block G hG Finset.univ hcover
        (blockMass block z) x + κ * (x p)^3 := by
  have h := StructuralActualScore.edgePolynomial_le terminal initial seed P E block G hG
    hcover kind hdecl z x hz hx
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty G |>.mp houter] at h
  simp only [Finset.sum_empty, add_zero] at h
  dsimp only [score]
  linarith

include houter hdecl in
theorem budget_of_positive_score (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (B κ u γ : ℝ) (hγ : 0 < γ)
    (hZ : ∀ e, 2 * γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z ((typePartition kind).mass x) ≤ B)
    (hκ : κ ≤ u) (hgain : B < score G z x κ p) :
    totalDefect terminal initial seed P E block G hG Finset.univ hcover x <
      u * (x p)^3 / γ := by
  exact budget_of_score_bound terminal initial seed P E block G hG Finset.univ hcover
    (blockMass block z) x p (score G z x κ p)
    (rawMacro terminal initial seed E block z ((typePartition kind).mass x)) B κ u γ
    (hx p) hγ hZ hmacro hκ
    (score_le terminal initial seed P E block G houter hG hcover kind hdecl z x κ p hz hx) hgain

variable (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (hW : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) G)

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  terminal initial seed P E block rules G hW
local notation "hL" => StructuralCausalRules.local_avoidance
  terminal initial seed P E block G hC

include houter hdecl in
/-- Positive decorated gain, with an actual outer graph, produces a phase
witness and an embedded cylinder legal for every compiled finite table. -/
theorem phase_and_legal_cylinder_of_positive_score
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (hp : GuardedRootCode.candidates E (outer G) p = {payload terminal})
    (B κ u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z ((typePartition kind).mass x) ≤ B)
    (hκ : κ ≤ u) (hgain : B < score G z x κ p) :
    ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block G Finset.univ
        p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer G) b = {master terminal t} ∧
        ∃ C : Certificate terminal initial seed P E block G hC Finset.univ hcover x p c b,
          ∀ R ∈ rules, WindowLegal terminal initial seed P E block G hC Finset.univ hcover
            C R.shape R.allowed := by
  have hv : 0 ≤ v := le_trans (Finset.sum_nonneg fun a _ => hx a) hmass
  have hγpos : 0 < γ := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) hu) hv) hγ
  have hD := budget_of_positive_score terminal initial seed P E block G houter hL hcover kind hdecl
    z x p hz hx B κ u γ hγpos hZ hmacro hκ hgain
  exact phase_and_legal_cylinder_of_budget terminal initial seed P E block G Finset.univ hcover
    rules hW x hx (by simp) p (Finset.mem_univ p) hp u v γ hu hmass hγ hD

end TuranUniversality.StructuralThree.StructuralDecoratedCylinder
