module

public import TuranUniversality.StructuralThree.StructuralActualScore
public import TuranUniversality.StructuralThree.StructuralLegalCylinder

@[expose] public section

/-! # An actual positive hypergraph score produces a legal finite cylinder

This connects the edge polynomial of the original rooted hypergraph to
the actual seven physical defects, then to an embedded cylinder of equal
width whose declared master states satisfy every supplied finite window
table. The source graph is covered and fully declared. The macro cap,
root-block lower bounds, and inner cubic cap are explicit numerical
hypotheses; correctness of a particular universal-machine table is not
assumed or asserted here.
-/

namespace TuranUniversality.StructuralThree.StructuralScoreCylinder

open scoped BigOperators
open Weighted StructuralPhysicalTypes RootedGraphSplit DecodedMatchingExtraction
  StructuralActualScore StructuralCausalCylinder StructuralLegalCylinder

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [Fintype Data] [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (rules : List (StructuralWindowCompiler.Rule (Kind State terminal)))
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily terminal initial seed P E block rules) H)
  (hcover : Covered (outer H) (Finset.univ : Finset Data))
  (kind : Data → Kind State terminal)
  (hdecl : ∀ a, GuardedRootCode.candidates E (outer H) a = {kind a})

local notation "hC" => StructuralWindowCompiler.causal_avoidance
  terminal initial seed P E block rules H hH
local notation "hL" => StructuralCausalRules.local_avoidance
  terminal initial seed P E block H hC

include hdecl in
/-- The source graph's own score above the supplied macro cap forces
a phase witness and a finite, embedded, uniformly wide actual cylinder
legal for all tables compiled into its avoided family. -/
theorem phase_and_legal_cylinder_of_positive_score
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hx : ∀ a, 0 ≤ x a)
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (B κ u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z ((typePartition kind).mass x) ≤ B)
    (hinner : (∑ e ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ e, x a) ≤ κ*(x p)^3)
    (hκ : κ ≤ u) (hgain : B < H.edgePolynomial (Sum.elim z x)) :
    ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H Finset.univ
        p c b₀ b₁ ∧
      ∃ b t, terminal t = true ∧
        GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
        ∃ C : Certificate terminal initial seed P E block H hC Finset.univ hcover x p c b,
          ∀ R ∈ rules, WindowLegal terminal initial seed P E block H hC Finset.univ hcover
            C R.shape R.allowed := by
  have hv : 0 ≤ v := le_trans (Finset.sum_nonneg fun a _ => hx a) hmass
  have hγpos : 0 < γ := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) hu) hv) hγ
  have hD := budget_of_positive_score terminal initial seed P E block H hL hcover kind hdecl
    z x p hz hx B κ u γ hγpos hZ hmacro hinner hκ hgain
  exact phase_and_legal_cylinder_of_budget terminal initial seed P E block H Finset.univ hcover
    rules hH x hx (by simp) p (Finset.mem_univ p) hp u v γ hu hmass hγ hD

include hdecl in
/-- On a reduced carrier with positive data weights, the extraction's
coverage is a consequence. The source score, finite rules and numerical
caps are unchanged. -/
theorem phase_and_legal_cylinder_of_reduced_positive_score
    (z : Roots → ℝ) (x : Data → ℝ) (p : Data)
    (hz : ∀ r, 0 ≤ z r) (hpos : ∀ a, 0 < x a)
    (hred : FiniteDecoratedReduction.Reduced (outer H)
      RootedRandomReduction.dataVertices (Sum.elim z x))
    (hp : GuardedRootCode.candidates E (outer H) p = {payload terminal})
    (B κ u v γ : ℝ) (hu : 0 ≤ u) (hmass : ∑ a, x a ≤ v)
    (hγ : 128*u*v < γ)
    (hZ : ∀ e, 2*γ ≤ blockMass block z e)
    (hmacro : rawMacro terminal initial seed E block z ((typePartition kind).mass x) ≤ B)
    (hinner : (∑ e ∈ (RootedModel.ofRGraph H).dataTriples, ∏ a ∈ e, x a) ≤ κ*(x p)^3)
    (hκ : κ ≤ u) (hgain : B < H.edgePolynomial (Sum.elim z x)) :
    ∃ hcover : Covered (outer H) (Finset.univ : Finset Data),
      ∃ c b₀ b₁, StructuralPhaseCompletion.Witness terminal initial seed E block H Finset.univ
          p c b₀ b₁ ∧
        ∃ b t, terminal t = true ∧
          GuardedRootCode.candidates E (outer H) b = {master terminal t} ∧
          ∃ C : Certificate terminal initial seed P E block H hC Finset.univ hcover x p c b,
            ∀ R ∈ rules, WindowLegal terminal initial seed P E block H hC Finset.univ hcover
              C R.shape R.allowed := by
  have hcov : Covered (outer H) (Finset.univ : Finset Data) :=
    covered_of_reduced (outer H) (Sum.elim z x) Finset.univ (outer_isOuter H) hred
      (fun a _ => hpos a)
  refine ⟨hcov, ?_⟩
  exact phase_and_legal_cylinder_of_positive_score terminal initial seed P E block rules H hH
    hcov kind hdecl z x p hz (fun a => (hpos a).le) hp B κ u v γ hu hmass hγ hZ hmacro hinner
    hκ hgain

end TuranUniversality.StructuralThree.StructuralScoreCylinder
