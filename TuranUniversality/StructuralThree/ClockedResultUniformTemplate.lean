module

public import TuranUniversality.StructuralThree.ClockedResultHeavyAtoms
public import TuranUniversality.StructuralThree.ClockedResultCorePalette

/-!
# Uniform original-weight template classification of true near-optimal results

A single positive role margin is fixed before any accuracy or sampling
scale is chosen.  Near-optimal results have exactly the canonical number
of heavy original data vertices, their original core palette is exact,
and their actual declared support approaches its canonical extension in
weighted edit distance.  Every premise refers to the original score.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultUniformTemplate

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes RootedGraphSplit
  ClockedResultAmbiguity ClockedResultClosedCore ClockedResultStability ClockedOptimizerConvergence

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000
set_option maxHeartbeats 800000

universe u
variable (p : Parameters) (β : BinaryWord) (A : History p β)

theorem exists_uniform : ∃ η : ℝ, 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (Data : Type u) [Fintype Data] [DecidableEq Data],
      ∀ R : ReductionResult p β (Data := Data), densityScore p β - δ ≤ R.score →
      ∃ C : Selection p β R A, C.HasBounds ∧
      ∃ d : Carrier p β R,
      ∃ hd : declaredKind p β R d = neutral (StructuralClockedMachine.terminal p.padding),
        dist C.weights (ClockedOptimizers.optimizer p β A C.phase) < ε ∧
        ambiguity p β R < ε ∧
        |R.coefficient - ClockedCompletedUpper.innerCoefficient β| < ε ∧
        (∀ r,η < R.terminal.weights (.inl r)) ∧
        (∀ v : Core A ⊕ Unit,η < R.terminal.weights (.inr (C.namedDataEmbedding d hd v))) ∧
        Selection.heavyData (R := R) (η/2) = Finset.univ.image (C.namedDataEmbedding d hd) ∧
        (Selection.heavyData (R := R) (η/2)).card = Fintype.card (Core A) + 1 ∧
        C.originalCoreGraph = (presentation p A C.phase).graph ∧
        ((graph p β R).edgeSymmDifference C.physicalPatch).edgePolynomial
          (originalDeclaredWeight p β R) < ε ∧
        (∀ I : Finset Data,
          (∀ b ∈ I,∃ k : p.PhysicalKinds,
            GuardedRootCode.candidates (codePairs p.scalar.codes) R.outerGraph b = {k} ∧
              k ≠ neutral (StructuralClockedMachine.terminal p.padding)) →
          ∑ b ∈ I,(C.originalExteriorWeight b)^2 ≤ ε) := by
  obtain ⟨η,hη,hstab⟩ := exists_uniform_original_stability.{u} p β A
  refine ⟨η,hη,?_⟩
  intro ε hε
  let ε₀ := min ε (η/2)
  have hε₀ : 0 < ε₀ := lt_min hε (half_pos hη)
  obtain ⟨δ₀,hδ₀,hnear⟩ := hstab ε₀ hε₀
  let bounds : Fin 6 → ℝ := ![δ₀,(densityScore p β-p.scalar.macroMaximum)/2,
    ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (η/2)/2,
    ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (ε/4)/2,
    ε/4,η^3/2]
  have hbpos : ∀ i,0 < bounds i := by
    intro i
    fin_cases i
    · exact hδ₀
    · exact half_pos (sub_pos.mpr (macro_lt_densityScore p β A))
    · exact half_pos (mul_pos (ClockedDeclaredMargins.gamma_pos p)
        (ClockedExteriorAtoms.threshold_pos p (η/2) (half_pos hη)))
    · exact half_pos (mul_pos (ClockedDeclaredMargins.gamma_pos p)
        (ClockedExteriorAtoms.threshold_pos p (ε/4) (by positivity)))
    · exact div_pos hε (by norm_num)
    · exact half_pos (pow_pos hη 3)
  obtain ⟨δ,hδ,hb⟩ := exists_positive_lower bounds hbpos
  refine ⟨δ,hδ,?_⟩
  intro Data _ _ R hR
  have h0 : δ ≤ δ₀ := hb 0
  have h1 : δ ≤ (densityScore p β-p.scalar.macroMaximum)/2 := hb 1
  have h2 : δ ≤ ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (η/2)/2 := hb 2
  have h3 : δ ≤ ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (ε/4)/2 := hb 3
  have h4 : δ ≤ ε/4 := hb 4
  have h5 : δ ≤ η^3/2 := hb 5
  obtain ⟨C,hC,hdist,hamb,hcoeff,hroot,hcore,hneutral,hsquares⟩ :=
    hnear Data R (by linarith)
  obtain ⟨d,hd,_,hdmass⟩ := ClockedNeutralAtom.exists_original_neutral_atom p β R A C hC η hη.le hneutral
  have hgain : p.scalar.macroMaximum < R.score := by linarith [macro_lt_densityScore p β A]
  have hηcut : densityScore p β-R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (η/2) := by
    have hh := mul_pos (ClockedDeclaredMargins.gamma_pos p)
      (ClockedExteriorAtoms.threshold_pos p (η/2) (half_pos hη))
    linarith
  have hωcut : densityScore p β-R.score <
      ClockedDeclaredMargins.gamma p * ClockedExteriorAtoms.threshold p (ε/4) := by
    have hh := mul_pos (ClockedDeclaredMargins.gamma_pos p)
      (ClockedExteriorAtoms.threshold_pos p (ε/4) (by positivity))
    linarith
  have hambη : ambiguity p β R < η/2 := hamb.trans_le (min_le_right _ _)
  have hcoreη : ∀ i,η/2 ≤ R.terminal.weights (.inr (C.originalEmbedding i)) := by
    intro i
    linarith [hcore i]
  have hneutη : η/2 ≤ R.terminal.weights (.inr (toOriginal p β R d)) := by linarith
  refine ⟨C,hC,d,hd,hdist.trans_le (min_le_left _ _),hamb.trans_le (min_le_left _ _),
    hcoeff.trans_le (min_le_left _ _),hroot,?_,
    C.heavyData_eq hC (η/2) (half_pos hη) hambη hηcut d hd hcoreη hneutη,
    C.heavyData_card hC (η/2) (half_pos hη) hambη hηcut d hd hcoreη hneutη,?_,?_,?_⟩
  · intro v
    cases v with
    | inl i => exact hcore i
    | inr u => exact hdmass
  · apply C.original_core_eq_of_gap hC hgain η hη.le
      (fun r => (hroot r).le) (fun i => (hcore i).le)
    have hh := pow_pos hη 3
    linarith
  · have hh := C.original_physicalPatch_edit_le_of_deficit hC hgain (ε/4) (by positivity) hωcut
    linarith
  · intro I hI
    exact (hsquares I hI).trans (min_le_left _ _)

end TuranUniversality.StructuralThree.ClockedResultUniformTemplate
