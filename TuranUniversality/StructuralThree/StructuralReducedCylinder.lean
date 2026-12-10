module

public import TuranUniversality.StructuralThree.OrdinaryDecoratedSupport
public import TuranUniversality.StructuralThree.StructuralDecoratedCylinder

@[expose] public section

/-! # An actual normalized ordinary model yields a cylinder

The proved ordinary reduction supplies coverage, a genuine hom-free inner
coefficient, and a positive active payload whenever its decorated score
exceeds the macro cap. Only declaration of the positive carrier and the
numerical macro/localization inequalities remain as hypotheses here.
All finite window rules of the original compiler are retained.
-/

namespace TuranUniversality.StructuralThree.StructuralReducedCylinder

open scoped BigOperators
open Weighted StructuralPhysicalTypes RootedGraphSplit StructuralActualScore
  StructuralCausalCylinder StructuralLegalCylinder OrdinaryDecoratedReduction
  OrdinaryDecoratedSupport ProtectedReducedBridge

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (R : Result (Data := Data) P E (payload terminal) block
    (StructuralWindowCompiler.family terminal initial seed rules))

local notation "G" => OrdinaryDecoratedSupport.graph R
local notation "z" => rootWeight R
local notation "x" => dataWeight R
local notation "hW" => OrdinaryDecoratedSupport.free R
  (StructuralWindowCompiler.positive terminal initial seed rules)
local notation "hC" => StructuralWindowCompiler.causal_avoidance
  terminal initial seed P E block rules G hW
local notation "hL" => StructuralCausalRules.local_avoidance
  terminal initial seed P E block G hC
local notation "hcover" => OrdinaryDecoratedSupport.covered R

/-- The declaration and numerical hypotheses apply only to the actual
coarse positive support. Neither coverage, the active location, its type,
nor an independent inner cubic estimate is supplied by the caller. -/
theorem phase_and_legal_cylinder
    (kind : Data → Kind State terminal)
    (hdecl : ∀ a ∈ dataSupport R.terminal.weights,
      GuardedRootCode.candidates E R.outerGraph a = {kind a})
    (B u v γ : ℝ) (hu : 0 ≤ u)
    (hmass : ∑ a : Data, R.terminal.weights (Sum.inr a) ≤ v)
    (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z
      ((typePartition kind).mass (fun a : Data => R.terminal.weights (Sum.inr a))) ≤ B)
    (hinner : turanDensity P / 6 ≤ u) (hgain : B < R.score) :
    ∃ p c b₀ b₁ : Carrier R,
      StructuralPhaseCompletion.Witness terminal initial seed E block G Finset.univ p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer G) b = {master terminal t} ∧
        ∃ C : Certificate terminal initial seed P E block G hC Finset.univ hcover x p c b,
          ∀ T ∈ rules, WindowLegal terminal initial seed P E block G hC Finset.univ hcover
            C T.shape T.allowed := by
  let kind' : Carrier R → Kind State terminal := fun a => kind a.val
  have hd : ∀ a, GuardedRootCode.candidates E (outer G) a = {kind' a} := by
    intro a
    rw [OrdinaryDecoratedSupport.candidates]
    exact hdecl a.val a.property
  have hmacro' : rawMacro terminal initial seed E block z ((typePartition kind').mass x) ≤ B := by
    simpa only [kind', OrdinaryDecoratedSupport.typeMass] using hmacro
  have hbound : (G).edgePolynomial (Sum.elim z x) ≤ B :=
    (StructuralDecoratedCylinder.outer_score_le_macro terminal initial seed P E block G
      (OrdinaryDecoratedSupport.isOuter R) hL hcover kind' hd z x
      (rootWeight_nonneg R) (fun a => (dataWeight_pos R a).le)).trans hmacro'
  obtain ⟨p, hp⟩ := exists_positive_active_of_gain R B hbound hgain
  have hpdecl := active_payload R p hp (kind p.val) (hdecl p.val p.property)
  have hgain' : B < StructuralDecoratedCylinder.score G z x R.coefficient p := by
    simpa only [score_of_active R p hp, StructuralDecoratedCylinder.score] using hgain
  obtain ⟨c, b₀, b₁, hphase, hrest⟩ :=
    StructuralDecoratedCylinder.phase_and_legal_cylinder_of_positive_score
      terminal initial seed P E block G (OrdinaryDecoratedSupport.isOuter R) hcover kind' hd rules hW
      z x p (rootWeight_nonneg R) (fun a => (dataWeight_pos R a).le) hpdecl
      B R.coefficient u v γ hu (by simpa only [OrdinaryDecoratedSupport.mass] using hmass)
      hγ hZ hmacro' (R.coefficient_le_density.trans hinner) hgain'
  exact ⟨p, c, b₀, b₁, hphase, hrest⟩

end TuranUniversality.StructuralThree.StructuralReducedCylinder
