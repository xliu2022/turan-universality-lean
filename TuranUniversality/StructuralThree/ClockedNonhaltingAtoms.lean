module

public import TuranUniversality.StructuralThree.StructuralClockedIndexedExtinction
public import TuranUniversality.StructuralThree.ClockedNonhaltingDefect

/-! # Original-weight atom bounds for the fixed ordinary construction -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedNonhaltingAtoms

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def threshold (p : Parameters) (ε : ℝ) (widthBound : ℕ) : ℝ :=
  StructuralClockedIndexedExtinction.threshold (Γ := TapeAlphabet)
    (Λ := StatePadding.MachineState p.padding) ε widthBound

theorem threshold_pos (p : Parameters) (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) :
    0 < threshold p ε widthBound := StructuralClockedIndexedExtinction.threshold_pos ε hε widthBound

universe u
variable (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (G : RGraph (p.Roots ⊕ Data) 3)
  (hG : RootedGraphPatterns.Free (p.rootedFamily β) G)
  (hcover : DecodedMatchingExtraction.Covered (outer G) Finset.univ)
  (x : Data → ℝ) (hx : ∀ a, 0 ≤ x a) (hmass : ∑ a, x a ≤ 1)
  (ε : ℝ) (hε : 0 < ε) (widthBound : ℕ) (hwidth : 32 / ε ≤ (widthBound : ℝ))
  (hD : ClockedNonhaltingDefect.defect p β G hG hcover x < threshold p ε widthBound)

include hβ hx hmass hε hwidth hD in
theorem indexed_lt (a : Data) (k : p.PhysicalKinds)
    (hdecl : GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {k})
    (hk : k ≠ neutral (StructuralClockedMachine.terminal p.padding)) : x a < ε :=
  StructuralClockedIndexedExtinction.indexed_lt (StatePadding.universalMachine p.padding)
    (tapeInput (encodeWord β)) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock G hG Finset.univ hcover
    (fun hh => hβ ((p.machine_correct β).mp hh)) x hx hmass (by simp)
    ε hε widthBound hwidth hD a (Finset.mem_univ a) k hdecl hk

include hβ hx hmass hε hwidth hD in
theorem indexed_square_le (I : Finset Data)
    (hI : ∀ a ∈ I, ∃ k : p.PhysicalKinds,
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer G) a = {k} ∧
        k ≠ neutral (StructuralClockedMachine.terminal p.padding)) :
    ∑ a ∈ I, (x a)^2 ≤ ε :=
  StructuralClockedIndexedExtinction.indexed_square_le (StatePadding.universalMachine p.padding)
    (tapeInput (encodeWord β)) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) p.scalar.rootBlock G hG Finset.univ hcover
    (fun hh => hβ ((p.machine_correct β).mp hh)) x hx hmass (by simp)
    ε hε widthBound hwidth hD I (Finset.subset_univ _) hI

end TuranUniversality.StructuralThree.ClockedNonhaltingAtoms
