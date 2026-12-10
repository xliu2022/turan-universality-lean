module

public import TuranUniversality.StructuralThree.ClockedClosedCore

/-! # A true score-deficit modulus for the actual canonical exterior -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedClosedCoreAtoms

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  CompletedProfile StructuralPhysicalTypes RootedGraphSplit ClockedDeclaredMargins ClockedClosedCore

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def threshold (p : Parameters) (β : BinaryWord) (ε : ℝ) : ℝ :=
  min ((densityScore p β - p.scalar.macroMaximum) / 2)
    (gamma p * ClockedExteriorAtoms.threshold p ε / 2)

theorem threshold_pos (p : Parameters) (β : BinaryWord) (A : History p β)
    (ε : ℝ) (hε : 0 < ε) : 0 < threshold p β ε := by
  apply lt_min
  · exact half_pos (sub_pos.mpr (macro_lt_densityScore p β A))
  · exact half_pos (mul_pos (gamma_pos p) (ClockedExteriorAtoms.threshold_pos p ε hε))

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (kind : Data → p.PhysicalKinds) (A : History p β)
  (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data) (κ : ℝ)
  (hp : ProbabilityWeights (Sum.elim z x))

include hp in
theorem exterior_mass_le_one (phase : Bool) (Q : Comparison p β G hG hcover A phase kind z x a κ) :
    ∑ b, Q.exteriorWeights b ≤ 1 := by
  have htotal := hp.2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at htotal
  have hroots : 0 ≤ ∑ r, z r := Finset.sum_nonneg fun r _ => hp.1 (.inl r)
  exact (Q.exteriorWeights_sum_le (fun b => hp.1 (.inr b))).trans (by linarith)

variable (houter : RootShadow.IsOuter G)
  (hdecl : ∀ b, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) b = {kind b})
  (hpay : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a =
    {payload (StructuralClockedMachine.terminal p.padding)})
  (hκ : κ ≤ ClockedCompletedUpper.innerCoefficient β)

include hp houter hdecl hpay hκ in
/-- Small deficit in the actual ordinary density supplies one canonical
core whose entire original indexed exterior has small square mass.
The threshold is independent of the size of the host graph. -/
theorem exists_comparison_of_near (ε : ℝ) (hε : 0 < ε)
    (hnear : densityScore p β - threshold p β ε ≤ StructuralDecoratedCylinder.score G z x κ a) :
    ∃ phase : Bool, ∃ Q : Comparison p β G hG hcover A phase kind z x a κ,
      Q.ExactExterior (ClockedClosedCore.moduleDefect p β G hG hcover) ∧
      ClockedExteriorAtoms.AnchorsZero p β G hG hcover Q.exteriorWeights ∧
      gamma p * ClockedNonhaltingDefect.defect p β G hG hcover Q.exteriorWeights ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      (ClockedCompletedUpper.innerCoefficient β - κ) * (x a)^3 ≤
        densityScore p β - StructuralDecoratedCylinder.score G z x κ a ∧
      StructuralDecoratedCylinder.score G z x κ a ≤ completedScore p A phase Q.weights ∧
      completedScore p A phase Q.weights ≤ densityScore p β ∧
      (∀ b k, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) b = {k} →
        k ≠ neutral (StructuralClockedMachine.terminal p.padding) → Q.exteriorWeights b < ε) ∧
      (∀ I : Finset Data,
        (∀ b ∈ I, ∃ k : p.PhysicalKinds,
          GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) b = {k} ∧
          k ≠ neutral (StructuralClockedMachine.terminal p.padding)) →
        ∑ b ∈ I, (Q.exteriorWeights b)^2 ≤ ε) := by
  have hstrip : densityScore p β - (densityScore p β - p.scalar.macroMaximum) / 2 ≤
      StructuralDecoratedCylinder.score G z x κ a := by
    have hm := min_le_left ((densityScore p β - p.scalar.macroMaximum) / 2)
      (gamma p * ClockedExteriorAtoms.threshold p ε / 2)
    change threshold p β ε ≤ _ at hm
    linarith
  obtain ⟨phase, Q, hclosed, hanchor, hbudget, hcoeff, hlower, hupper⟩ :=
    ClockedClosedCore.exists_comparison_of_near p β G hG hcover houter kind hdecl A z x a κ hp hpay hκ hstrip
  have hx := Q.exteriorWeights_nonneg (fun b => hp.1 (.inr b))
  have hmass := exterior_mass_le_one p β G hG hcover kind A z x a κ hp phase Q
  have hsmall : densityScore p β - StructuralDecoratedCylinder.score G z x κ a <
      gamma p * ClockedExteriorAtoms.threshold p ε := by
    have hm := min_le_right ((densityScore p β - p.scalar.macroMaximum) / 2)
      (gamma p * ClockedExteriorAtoms.threshold p ε / 2)
    change threshold p β ε ≤ _ at hm
    have hpos := mul_pos (gamma_pos p) (ClockedExteriorAtoms.threshold_pos p ε hε)
    linarith
  have hD : ClockedNonhaltingDefect.defect p β G hG hcover Q.exteriorWeights <
      ClockedExteriorAtoms.threshold p ε :=
    (mul_lt_mul_iff_right₀ (gamma_pos p)).mp (lt_of_le_of_lt hbudget hsmall)
  refine ⟨phase, Q, hclosed, hanchor, hbudget, hcoeff, hlower, hupper, ?_, ?_⟩
  · intro b k hb hk
    exact ClockedExteriorAtoms.indexed_lt p β G hG hcover Q.exteriorWeights hx hmass hanchor ε hε hD b k hb hk
  · intro I hI
    exact ClockedExteriorAtoms.indexed_square_le p β G hG hcover Q.exteriorWeights hx hmass hanchor ε hε hD I hI

end TuranUniversality.StructuralThree.ClockedClosedCoreAtoms
