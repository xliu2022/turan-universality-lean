module

public import TuranUniversality.StructuralThree.ActualModuleLinkBounds
public import TuranUniversality.StructuralThree.ActualDeclaredScore

@[expose] public section

/-! # Actual graph score and the seven physical defects

The source graph's own four edge shapes give the raw macro upper bound,
with its actual seven defects and its unchanged data-only edge sum. On a
fully declared covered carrier this discharges the score-comparison input
of the positive-gain argument. Macro localization and the upper bound on
the inner contribution remain explicit separate obligations.
-/

namespace TuranUniversality.StructuralThree.StructuralActualScore

open scoped BigOperators
open Weighted StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralLocalCompiler StructuralPhysicalDefect

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]

noncomputable def blockMass (block : Roots → Block) (z : Roots → ℝ) (e : Module) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => block r = some e), z r

omit [DecidableEq Roots] in
theorem sum_blockMass (block : Roots → Block) (z : Roots → ℝ) (b : Module → ℝ) :
    (∑ e, blockMass block z e * b e) =
      ∑ r, z r * (match block r with | none => 0 | some e => b e) := by
  simp only [blockMass, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  cases block r <;> simp

/-- The finite macro expression for the literal code and module root blocks. -/
noncomputable def rawMacro (E : Kind State terminal → Finset (Finset Roots))
    (block : Roots → Block) (z : Roots → ℝ) (y : Kind State terminal → ℝ) : ℝ :=
  elementary Finset.univ z 3 +
    (∑ A, ActualDeclaredScore.codeCoefficient E z A * y A) +
    rootMass z * elementary Finset.univ y 2 +
    ∑ e, blockMass block z e * (modules terminal initial seed e).correction y

/-- Specializing the literal code recovers the existing V5 macro polynomial. -/
theorem macro_eq_phi (T : ScalarData Roots (Kind State terminal) Module)
    (hmodules : ∀ e, T.modules e = modules terminal initial seed e)
    (z : Roots → ℝ) (y : Kind State terminal → ℝ) :
    rawMacro terminal initial seed (codePairs T.codes) T.rootBlock z y = T.phi z y := by
  simp only [rawMacro, ScalarData.phi, ActualDeclaredScore.codeCoefficient_matching,
    ScalarData.correction, ScalarData.moduleWeight, ScalarData.moduleRoots,
    blockMass, hmodules]

variable {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})

local notation "Q" => typePartition kind
local notation "D" => moduleDefect terminal initial seed P E block H hH Finset.univ hcover
local notation "Penalty" => weightedPenalty terminal initial seed P E block H hH
  Finset.univ hcover

include hdecl in
theorem oneRoot_weight_le (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    (∑ r, z r * ∑ p ∈ (RootedModel.ofRGraph H).dataLink r, ∏ a ∈ p, x a) ≤
      rootMass z * elementary Finset.univ ((Q).mass x) 2 +
      (∑ e, blockMass block z e * (modules terminal initial seed e).correction ((Q).mass x)) -
      Penalty (blockMass block z) x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_mul_of_nonneg_left
      (ActualModuleLinkBounds.dataLink_weight_le terminal initial seed P E block H hH
        hcover kind hdecl r x hx) (hz r)
  have heq : (∑ r, z r * (elementary Finset.univ ((Q).mass x) 2 +
      (match block r with
      | none => 0
      | some e => (modules terminal initial seed e).correction ((Q).mass x) - D x e / 2))) =
      rootMass z * elementary Finset.univ ((Q).mass x) 2 +
      (∑ e, blockMass block z e * (modules terminal initial seed e).correction ((Q).mass x)) -
      Penalty (blockMass block z) x := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← sum_blockMass]
    simp_rw [mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    unfold rootMass weightedPenalty
    ring
  exact heq ▸ h

include hdecl in
/-- The raw upper bound for the original finite graph. Every defect on
the right is extracted from its actual typed incidences. -/
theorem edgePolynomial_le (z : Roots → ℝ) (x : Data → ℝ)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a) :
    H.edgePolynomial (Sum.elim z x) ≤
      rawMacro terminal initial seed E block z ((Q).mass x) -
      Penalty (blockMass block z) x +
      (∑ p ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ p, x a) := by
  have h := ActualDeclaredScore.decomposition_bound_of_sum E H kind hdecl z x hz hx _
    (oneRoot_weight_le terminal initial seed P E block H hH hcover kind hdecl z x hz hx)
  unfold rawMacro
  linarith

include hdecl in
/-- An actual positive score now implies the physical budget. Only the
macro cap, root-block lower bounds and the inner cubic cap are supplied. -/
theorem budget_of_positive_score (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (B κ u γ : ℝ) (hγ : 0 < γ)
    (hZ : ∀ e, 2 * γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z ((Q).mass x) ≤ B)
    (hinner : (∑ e ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ e, x a) ≤ κ * (x p)^3)
    (hκ : κ ≤ u) (hgain : B < H.edgePolynomial (Sum.elim z x)) :
    totalDefect terminal initial seed P E block H hH Finset.univ hcover x <
      u * (x p)^3 / γ := by
  apply budget_of_score_bound terminal initial seed P E block H hH Finset.univ hcover
    (blockMass block z) x p (H.edgePolynomial (Sum.elim z x))
    (rawMacro terminal initial seed E block z ((Q).mass x)) B κ u γ
    (hx p) hγ hZ hmacro hκ ?_ hgain
  have h := edgePolynomial_le terminal initial seed P E block H hH hcover kind hdecl z x hz hx
  linarith

end TuranUniversality.StructuralThree.StructuralActualScore
