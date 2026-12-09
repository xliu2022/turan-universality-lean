module

public import TuranUniversality.StructuralThree.MacroPolynomial
public import TuranUniversality.Hypergraph.PartitionCounts
public import Mathlib.Data.List.Pi
public import Mathlib.Data.List.MinMax

@[expose] public section

/-! # Executable rational searches on a finite probability simplex

The coordinate enumeration is explicit input. The algorithms use Cartesian
products of lists, natural-number sum tests, and exact rational comparisons.
No choice of an ordering or conversion of a finset to a list is needed.
The real rounding theorem is used only to prove coverage of the rational grid.
-/

namespace TuranUniversality.StructuralThree.SimplexGrid

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Integer count vectors of total `N`, enumerated by a finite list product.
The supplied list may contain repetitions; only coverage is required. -/
def counts (verts : List V) (cover : ∀ v, v ∈ verts) (N : ℕ) : List (V → ℕ) :=
  ((List.pi verts fun _ => List.range (N + 1)).map
    (fun f v => f v (cover v))).filter (fun d => decide ((∑ v, d v) = N))

/-- The rational weighting associated with an integer count vector. -/
def weights (N : ℕ) (d : V → ℕ) : V → ℚ := fun v => (d v : ℚ) / N

/-- All normalized integer count vectors on the denominator-`N` grid. -/
def points (verts : List V) (cover : ∀ v, v ∈ verts) (N : ℕ) : List (V → ℚ) :=
  (counts verts cover N).map (weights N)

/-- An exact rational maximizer on the finite grid. The explicit vertex
supplies a total fallback; the grid-membership proof shows it is never used. -/
def maximizer (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V)
    (T : RationalPolynomialData V) (N : ℕ) : V → ℚ :=
  ((points verts cover N).argmax T.evalRat).getD (fun v => if v = v₀ then 1 else 0)

/-- Every nonnegative integer vector with the prescribed total is enumerated. -/
theorem mem_counts_iff (verts : List V) (cover : ∀ v, v ∈ verts) (N : ℕ)
    (d : V → ℕ) : d ∈ counts verts cover N ↔ (∑ v, d v) = N := by
  simp only [counts, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hd
    refine ⟨⟨(fun v _ => d v), ?_, rfl⟩, hd⟩
    apply (List.mem_pi (fun _ => List.range (N + 1)) _).mpr
    intro v hv
    apply List.mem_range.mpr
    have hle : d v ≤ N := by
      calc
        d v ≤ ∑ w, d w :=
          Finset.single_le_sum (fun w _ => Nat.zero_le (d w)) (Finset.mem_univ v)
        _ = N := hd
    omega

theorem mem_points_iff (verts : List V) (cover : ∀ v, v ∈ verts) (N : ℕ)
    (p : V → ℚ) : p ∈ points verts cover N ↔
      ∃ d : V → ℕ, (∑ v, d v) = N ∧ weights N d = p := by
  simp only [points, List.mem_map, mem_counts_iff]

theorem weights_mem_points (verts : List V) (cover : ∀ v, v ∈ verts)
    (N : ℕ) (d : V → ℕ) (hd : (∑ v, d v) = N) :
    weights N d ∈ points verts cover N :=
  (mem_points_iff verts cover N _).mpr ⟨d, hd, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem weights_nonneg (N : ℕ) (d : V → ℕ) (v : V) : 0 ≤ weights N d v := by
  unfold weights
  positivity

omit [DecidableEq V] in
theorem weights_sum (N : ℕ) (hN : 0 < N) (d : V → ℕ) (hd : (∑ v, d v) = N) :
    (∑ v, weights N d v) = 1 := by
  simp only [weights, ← Finset.sum_div, ← Nat.cast_sum, hd]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hN)

omit [DecidableEq V] in
theorem weights_probability (N : ℕ) (hN : 0 < N) (d : V → ℕ)
    (hd : (∑ v, d v) = N) : ProbabilityWeights (fun v => (weights N d v : ℝ)) := by
  constructor
  · intro v
    change (0 : ℝ) ≤ (weights N d v : ℝ)
    exact Rat.cast_nonneg.mpr (weights_nonneg N d v)
  · change (∑ v, (weights N d v : ℝ)) = 1
    rw [← Rat.cast_sum, weights_sum N hN d hd, Rat.cast_one]

theorem points_probability (verts : List V) (cover : ∀ v, v ∈ verts)
    (N : ℕ) (hN : 0 < N) (p : V → ℚ) (hp : p ∈ points verts cover N) :
    ProbabilityWeights (fun v => (p v : ℝ)) := by
  obtain ⟨d, hd, rfl⟩ := (mem_points_iff verts cover N p).mp hp
  exact weights_probability N hN d hd

/-- There is always a count vector, including at denominator zero. -/
theorem counts_ne_nil (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V) (N : ℕ) :
    counts verts cover N ≠ [] := by
  have hm : (fun v => if v = v₀ then N else 0) ∈ counts verts cover N := by
    apply (mem_counts_iff verts cover N _).mpr
    simp
  intro h
  simp only [h, List.not_mem_nil] at hm

theorem points_ne_nil (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V) (N : ℕ) :
    points verts cover N ≠ [] := by
  intro h
  apply counts_ne_nil verts cover v₀ N
  exact List.map_eq_nil_iff.mp h

/-- The returned weighting is the actual output of the finite `argmax`. -/
theorem maximizer_mem_argmax (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V)
    (T : RationalPolynomialData V) (N : ℕ) :
    maximizer verts cover v₀ T N ∈ (points verts cover N).argmax T.evalRat := by
  cases h : (points verts cover N).argmax T.evalRat with
  | none =>
      exact False.elim ((points_ne_nil verts cover v₀ N) (List.argmax_eq_none.mp h))
  | some p =>
      simp only [maximizer, h, Option.getD_some, Option.mem_some_iff]

theorem maximizer_mem (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V)
    (T : RationalPolynomialData V) (N : ℕ) :
    maximizer verts cover v₀ T N ∈ points verts cover N :=
  List.argmax_mem (maximizer_mem_argmax verts cover v₀ T N)

theorem maximizer_probability (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V)
    (T : RationalPolynomialData V) (N : ℕ) (hN : 0 < N) :
    ProbabilityWeights (fun v => (maximizer verts cover v₀ T N v : ℝ)) :=
  points_probability verts cover N hN _ (maximizer_mem verts cover v₀ T N)

/-- Exact rational maximization dominates every candidate on the grid. -/
theorem evalRat_le_maximizer (verts : List V) (cover : ∀ v, v ∈ verts) (v₀ : V)
    (T : RationalPolynomialData V) (N : ℕ) (p : V → ℚ)
    (hp : p ∈ points verts cover N) :
    T.evalRat p ≤ T.evalRat (maximizer verts cover v₀ T N) :=
  List.le_of_mem_argmax hp (maximizer_mem_argmax verts cover v₀ T N)

/-- Every real probability weighting has a grid representative with coordinate
error at most `1 / N`, obtained from the proved balanced floor/ceiling counts. -/
theorem exists_near (verts : List V) (cover : ∀ v, v ∈ verts)
    (p : V → ℝ) (hp : ProbabilityWeights p) (N : ℕ) (hN : 0 < N) :
    ∃ r : V → ℚ, r ∈ points verts cover N ∧
      ∀ v, |(r v : ℝ) - p v| ≤ 1 / (N : ℝ) := by
  obtain ⟨d, hd, hround⟩ := PartitionRounding.exists_floor_ceil_counts p hp N
  refine ⟨weights N d, weights_mem_points verts cover N d hd, fun v => ?_⟩
  have herr := PartitionRounding.floor_ceil_count_error (p v) (hp.1 v) N (d v) (hround v)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    |(weights N d v : ℝ) - p v| = |((d v : ℝ) - (N : ℝ) * p v) / N| := by
      congr 1
      simp only [weights, Rat.cast_div, Rat.cast_natCast]
      field_simp [ne_of_gt hNpos]
    _ = |(d v : ℝ) - (N : ℝ) * p v| / N := by
      rw [abs_div, abs_of_pos hNpos]
    _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right herr hNpos.le

end TuranUniversality.StructuralThree.SimplexGrid
