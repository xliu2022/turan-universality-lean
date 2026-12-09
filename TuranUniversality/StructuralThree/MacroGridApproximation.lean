module

public import TuranUniversality.StructuralThree.SimplexGrid
public import TuranUniversality.StructuralThree.RationalPolynomialBounds
public import TuranUniversality.StructuralThree.RationalRootAveraging
public import TuranUniversality.StructuralThree.MacroMaximum

@[expose] public section

/-! # Certified rational grid approximation of the actual macro maximum

The algorithm maximizes the exact rational score on an enumerated simplex
grid, then averages the actual root blocks. Its error estimate is derived
from grid coverage and the explicit coefficient bound of the actual score.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The exact rational maximizer returned by the finite simplex-grid search. -/
def gridMaximumWeights (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) : Roots ⊕ Kinds → ℚ :=
  SimplexGrid.maximizer verts cover a₀ S.phiTerms N

/-- The grid maximizer after executable averaging on its actual root blocks. -/
def averagedGridWeights (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) : Roots ⊕ Kinds → ℚ :=
  S.averageWeightsRat (S.gridMaximumWeights verts cover a₀ N)

/-- The exact rational score of the averaged search output. -/
def gridValue (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) : ℚ :=
  S.phiTerms.evalRat (S.averagedGridWeights verts cover a₀ N)

theorem phiTerms_eval (S : ScalarData Roots Kinds Modules) (p : Roots ⊕ Kinds → ℝ) :
    S.phiTerms.eval p = S.jointPhi p := by
  rw [← RationalPolynomialData.aeval_toPolynomial]
  exact S.aeval_phiPolynomial p

/-- The actual score is uniformly controlled on probability weights by
the rational constant computed from its actual finite monomials. -/
theorem jointPhi_abs_sub_le (S : ScalarData Roots Kinds Modules)
    (p r : Roots ⊕ Kinds → ℝ) (δ : ℝ)
    (hp : ProbabilityWeights p) (hr : ProbabilityWeights r)
    (hδ : 0 ≤ δ) (hnear : ∀ a, |p a - r a| ≤ δ) :
    |S.jointPhi p - S.jointPhi r| ≤ (S.phiTerms.lipschitzConstant : ℝ) * δ := by
  have h := S.phiTerms.eval_sub_eval_abs_le p r δ
    (fun a => ⟨hp.1 a, hp.apply_le_one a⟩)
    (fun a => ⟨hr.1 a, hr.apply_le_one a⟩) hδ hnear
  simpa only [S.phiTerms_eval] using h

theorem gridMaximumWeights_probability (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) (hN : 0 < N) :
    ProbabilityWeights (fun a => (S.gridMaximumWeights verts cover a₀ N a : ℝ)) :=
  SimplexGrid.maximizer_probability verts cover a₀ S.phiTerms N hN

theorem averagedGridWeights_probability (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) (hN : 0 < N) :
    ProbabilityWeights (fun a => (S.averagedGridWeights verts cover a₀ N a : ℝ)) :=
  S.averageWeightsRat_cast_probability _ (S.gridMaximumWeights_probability verts cover a₀ N hN)

theorem averagedGridWeights_blockConstant (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) :
    S.BlockConstant (fun r => (S.averagedGridWeights verts cover a₀ N (.inl r) : ℝ)) :=
  S.averageWeightsRat_blockConstant _

theorem gridValue_cast (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) :
    (S.gridValue verts cover a₀ N : ℝ) =
      S.jointPhi (fun a => (S.averagedGridWeights verts cover a₀ N a : ℝ)) :=
  S.phiTerms_evalRat_cast _

variable [Nonempty (Roots ⊕ Kinds)]

/-- Finite exact search approximates the true maximum with the explicit
coefficient bound divided by the grid denominator. -/
theorem gridMaximumWeights_error (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) (hN : 0 < N) :
    0 ≤ S.macroMaximum -
        S.jointPhi (fun a => (S.gridMaximumWeights verts cover a₀ N a : ℝ)) ∧
      S.macroMaximum - S.jointPhi (fun a => (S.gridMaximumWeights verts cover a₀ N a : ℝ)) ≤
        (S.phiTerms.lipschitzConstant : ℝ) / N := by
  refine ⟨sub_nonneg.mpr (S.jointPhi_le_macroMaximum _
    (S.gridMaximumWeights_probability verts cover a₀ N hN)), ?_⟩
  obtain ⟨r, hr, hnear⟩ := SimplexGrid.exists_near verts cover
    S.maximumWeights S.maximumWeights_probability N hN
  have hrp := SimplexGrid.points_probability verts cover N hN r hr
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have herr := S.jointPhi_abs_sub_le S.maximumWeights (fun a => (r a : ℝ)) (1 / N)
    S.maximumWeights_probability hrp (by positivity)
    (fun a => by simpa only [abs_sub_comm] using hnear a)
  have hdom : S.jointPhi (fun a => (r a : ℝ)) ≤
      S.jointPhi (fun a => (S.gridMaximumWeights verts cover a₀ N a : ℝ)) := by
    have h := SimplexGrid.evalRat_le_maximizer verts cover a₀ S.phiTerms N r hr
    have hcast : (S.phiTerms.evalRat r : ℝ) ≤
        (S.phiTerms.evalRat (S.gridMaximumWeights verts cover a₀ N) : ℝ) := by
      exact_mod_cast h
    simpa only [S.phiTerms_evalRat_cast] using hcast
  have hupper := (le_abs_self _).trans herr
  change S.macroMaximum - S.jointPhi (fun a => (r a : ℝ)) ≤
    (S.phiTerms.lipschitzConstant : ℝ) * (1 / N) at hupper
  calc
    _ ≤ S.macroMaximum - S.jointPhi (fun a => (r a : ℝ)) := sub_le_sub_left hdom _
    _ ≤ (S.phiTerms.lipschitzConstant : ℝ) / N := by simpa only [mul_one_div] using hupper

/-- The executable root averaging preserves the same approximation guarantee. -/
theorem averagedGridWeights_error (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) (hN : 0 < N)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    0 ≤ S.macroMaximum -
        S.jointPhi (fun a => (S.averagedGridWeights verts cover a₀ N a : ℝ)) ∧
      S.macroMaximum - S.jointPhi (fun a => (S.averagedGridWeights verts cover a₀ N a : ℝ)) ≤
        (S.phiTerms.lipschitzConstant : ℝ) / N := by
  refine ⟨sub_nonneg.mpr (S.jointPhi_le_macroMaximum _
    (S.averagedGridWeights_probability verts cover a₀ N hN)), ?_⟩
  have hmono := S.jointPhi_le_averageWeightsRat (S.gridMaximumWeights verts cover a₀ N)
    (S.gridMaximumWeights_probability verts cover a₀ N hN).1 hblocks
  exact (sub_le_sub_left hmono _).trans (S.gridMaximumWeights_error verts cover a₀ N hN).2

theorem gridValue_error (S : ScalarData Roots Kinds Modules)
    (verts : List (Roots ⊕ Kinds)) (cover : ∀ a, a ∈ verts)
    (a₀ : Roots ⊕ Kinds) (N : ℕ) (hN : 0 < N)
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card) :
    0 ≤ S.macroMaximum - (S.gridValue verts cover a₀ N : ℝ) ∧
      S.macroMaximum - (S.gridValue verts cover a₀ N : ℝ) ≤
        (S.phiTerms.lipschitzConstant : ℝ) / N := by
  rw [S.gridValue_cast]
  exact S.averagedGridWeights_error verts cover a₀ N hN hblocks

end TuranUniversality.StructuralThree.ScalarData
