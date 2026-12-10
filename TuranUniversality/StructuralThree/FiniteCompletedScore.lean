module

public import TuranUniversality.StructuralThree.SaturatedReservoirExtension
public import TuranUniversality.StructuralThree.FiniteReservoirModel
public import TuranUniversality.StructuralThree.CompletedProfile

/-!
# Actual finite graphs approximate the completed core score

Each reservoir coordinate is spread over `n` distinct vertices while all
core coordinates and core incidences remain unchanged.  The defect error
is exactly one explicit coefficient divided by `n`.  Consequently every
strict completed-score gain survives in an actual finite decorated graph.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.FiniteCompletedScore

open Weighted CompletedProfile Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

universe u v w t c
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

abbrev Reservoir (Kinds : Type v) (n : ℕ) := FiniteReservoirModel.Data Kinds n

def presentation (P : SaturatedPresentation S Data Components) (n : ℕ) :
    SaturatedPresentation S (Data ⊕ Reservoir Kinds n) (Components ⊕ Reservoir Kinds n) :=
  SaturatedReservoirExtension.presentation P Prod.fst

noncomputable def weights (n : ℕ) (p : Coord Roots Data Kinds → ℝ) :
    Roots ⊕ (Data ⊕ Reservoir Kinds n) → ℝ :=
  Sum.elim (root p) (Sum.elim (core p) (FiniteReservoirModel.weights n (reservoir p)))

omit [DecidableEq Roots] [DecidableEq Data] in
theorem probability (n : ℕ) (hn : 0 < n) (p : Coord Roots Data Kinds → ℝ)
    (hp : ProbabilityWeights p) : ProbabilityWeights (weights n p) := by
  constructor
  · intro a
    cases a with
    | inl r => exact hp.1 _
    | inr a =>
      cases a with
      | inl d => exact hp.1 _
      | inr d => exact div_nonneg (hp.1 (Sum.inr (Sum.inr d.1))) (Nat.cast_nonneg n)
  · simp only [weights, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [FiniteReservoirModel.total_mass n hn]
    simpa only [Fintype.sum_sum_type, root, core, reservoir] using hp.2

theorem extraDefect (n : ℕ) (hn : 0 < n) (z : Roots → ℝ) (y : Kinds → ℝ) :
    SaturatedReservoirExtension.extraDefect (S := S) Prod.fst z
      (FiniteReservoirModel.weights n y) = FiniteReservoirModel.errorCoefficient S z y / n := by
  simp only [SaturatedReservoirExtension.extraDefect, ModuleData.leftVertices,
    ModuleData.rightVertices, FiniteReservoirModel.square_sum n hn]
  simp only [← add_div, ← mul_div_assoc, ← Finset.sum_div,
    FiniteReservoirModel.errorCoefficient]
  ring

/-- The approximation error is an exact identity for the actual finite
outer graph. The payload cubic remains explicit until inner substitution. -/
theorem decorated_score (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (n : ℕ) (hn : 0 < n) (p : Coord Roots Data Kinds → ℝ) :
    (presentation P n).graph.edgePolynomial (weights n p) + κ*(core p o)^3 =
      score P o κ p - FiniteReservoirModel.errorCoefficient S (root p) (reservoir p) / n := by
  rw [presentation, weights, SaturatedReservoirExtension.edgePolynomial,
    FiniteReservoirModel.mass n hn, extraDefect n hn]
  unfold score aggregate
  ring

theorem score_tendsto (P : SaturatedPresentation S Data Components) (o : Data)
    (κ : ℝ) (p : Coord Roots Data Kinds → ℝ) :
    Tendsto (fun n => (presentation P (n+1)).graph.edgePolynomial (weights (n+1) p) +
      κ*(core p o)^3) atTop (𝓝 (score P o κ p)) := by
  simp_rw [decorated_score P o κ _ (Nat.succ_pos _) p]
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_const_div_atTop_nhds_zero_nat
      (FiniteReservoirModel.errorCoefficient S (root p) (reservoir p)))
  simpa only [sub_zero] using tendsto_const_nhds.sub h

/-- Any strict completed gain is witnessed with a finite number of
reservoir vertices, preserving probability and the full physical core. -/
theorem exists_strict_approximation (P : SaturatedPresentation S Data Components) (o : Data)
    (κ B : ℝ) (p : Coord Roots Data Kinds → ℝ) (hp : ProbabilityWeights p)
    (hgain : B < score P o κ p) :
    ∃ n : ℕ, 0 < n ∧ ProbabilityWeights (weights n p) ∧
      B < (presentation P n).graph.edgePolynomial (weights n p) + κ*(core p o)^3 := by
  have hev := (score_tendsto P o κ p).eventually (eventually_gt_nhds hgain)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n+1, Nat.succ_pos n, probability (n+1) (Nat.succ_pos n) p hp, hn⟩

end TuranUniversality.StructuralThree.FiniteCompletedScore
